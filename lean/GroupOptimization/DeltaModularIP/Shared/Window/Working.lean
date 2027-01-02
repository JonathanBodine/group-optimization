import Challenges.GroupConstrainedIP.Lemmas.LinearData
import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Contract
import GroupOptimization.GroupConstrainedIP.Lemmas.CircuitRows
import TrimodularIP.Reduction.Working
import TrimodularIP.Timing.Status
import TrimodularIP.Timing.WindowCode

/-!
# A proximity box in the original row coordinates

This variant uses Paper II's proximity bound
with a singleton group. It retains the original coefficients and uses a
closed radius. Only the widths are small indices. The endpoints, the
objective and the input matrix can still have long scalar encodings.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Window

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM.Machine

/-- A working LP vertex, plus an improving integer direction when the
original objective is unbounded on the relaxation. -/
structure Query (I : Instance) (Δ : ℕ) where
  v : Fractions I.n
  ray : Option (Vec ℤ I.n)

variable {I : Instance} {Δ : ℕ}

namespace Query

variable (Q : Query I Δ)

/-- In the unbounded case the box is used for integer feasibility. -/
def f : Vec ℤ I.n := if Q.ray.isSome then 0 else I.c

def lower : Vec ℤ I.m := fun i ↦ ⌈(overQ I.A *ᵥ Q.v.val) i - ((I.n * Δ : ℕ) : ℚ)⌉

def upper : Vec ℤ I.m := fun i ↦
  min ⌊(overQ I.A *ᵥ Q.v.val) i + ((I.n * Δ : ℕ) : ℚ)⌋ (I.b i)

/-- The working LP optimizes the same objective as the box. -/
structure Valid : Prop where
  positive : 1 ≤ Δ
  vertex : Vertex I.A (intVec ℚ I.b) Q.v.val
  lpOptimal : ∀ y, Circuits.realMat I.A *ᵥ y ≤ intVec ℝ I.b →
    intVec ℝ Q.f ⬝ᵥ y ≤ intVec ℝ Q.f ⬝ᵥ ratVec ℝ Q.v.val
  improving : ∀ d, Q.ray = some d → I.A *ᵥ d ≤ 0 ∧ 0 < I.c ⬝ᵥ d
  nearby : (∃ x, I.A *ᵥ x ≤ I.b) → ∃ z, I.A *ᵥ z ≤ I.b ∧
    (∀ x, I.A *ᵥ x ≤ I.b → Q.f ⬝ᵥ x ≤ Q.f ⬝ᵥ z) ∧
    ∀ i, |(overQ I.A *ᵥ (intVec ℚ z - Q.v.val)) i| ≤ ((I.n * Δ : ℕ) : ℚ)

/-- Required answer from the bounded maximization subroutine. -/
def Best : Option (Vec ℤ I.n) → Prop
  | none => ∀ x, ¬ (Q.lower ≤ I.A *ᵥ x ∧ I.A *ᵥ x ≤ Q.upper)
  | some z => (Q.lower ≤ I.A *ᵥ z ∧ I.A *ᵥ z ≤ Q.upper) ∧
      ∀ x, Q.lower ≤ I.A *ᵥ x ∧ I.A *ᵥ x ≤ Q.upper → Q.f ⬝ᵥ x ≤ Q.f ⬝ᵥ z

def recover (a : Option (Vec ℤ I.n)) : Answer I.n :=
  match a, Q.ray with
  | none, _ => .infeasible
  | some x, none => .optimal x
  | some x, some d => .unbounded x d

/-- The optional ray uses the same vector encoding as a box reply. -/
def vector {n : ℕ} : Option (Vec ℤ n) → Value
  | none => noResult
  | some x => withResult (.integerVector x)

def input : Value :=
  .pair (.fractions Q.v) (.pair (vector Q.ray) (.pair (.integerVector Q.f)
    (.pair (.integerVector Q.lower) (.pair (.integerVector Q.upper)
      (.vec I.m fun i ↦ .idx (Q.upper i - Q.lower i).toNat)))))

end Query

/-- A zero-column input is decided outright. At positive dimension a
direct answer is permitted only if it proves integer infeasibility. -/
def Reply (I : Instance) (Δ : ℕ) (out : Value) : Prop :=
  (∃ a, out = .pair (.bit false) (.ipAnswer a) ∧ I.Correct a ∧
    (I.n = 0 ∨ a = .infeasible)) ∨
  ∃ Q : Query I Δ, out = withResult Q.input ∧ Q.Valid ∧ 0 < I.n

end GroupOptimization.DeltaModularIP.Shared.Window

end

/-!
# Inward rounding in row space

A row of a zero-column matrix has image zero, so the radius-zero box
contains the center in that case as well. No bound on matrix entries is
needed. The argument follows the rounding step of TrimodularIP.Reduction.Window.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Window.Query

open Matrix Polyhedra IP GroupConstrainedIP

variable {I : Instance} {Δ : ℕ} {Q : Query I Δ}

theorem Valid.contains_center (h : Q.Valid) (i : Fin I.m) :
    (Q.lower i : ℚ) ≤ (overQ I.A *ᵥ Q.v.val) i ∧
    (overQ I.A *ᵥ Q.v.val) i ≤ (Q.upper i : ℚ) := by
  have hv : (overQ I.A *ᵥ Q.v.val) i ≤ (I.b i : ℚ) := h.vertex.1 i
  rw [lower, upper, Int.cast_min, le_min_iff]
  by_cases hn : I.n = 0
  · have hz : Q.v.val = 0 := funext fun j ↦ by have := j.isLt; omega
    exact ⟨by simp [hz, hn], by simp [hz, hn], hv⟩
  have hr : (1 : ℚ) ≤ ((I.n * Δ : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero hn) h.positive
  refine ⟨?_, ?_, hv⟩
  · linarith [Int.ceil_lt_add_one ((overQ I.A *ᵥ Q.v.val) i - ((I.n * Δ : ℕ) : ℚ))]
  · linarith [Int.lt_floor_add_one ((overQ I.A *ᵥ Q.v.val) i + ((I.n * Δ : ℕ) : ℚ))]

theorem Valid.ordered (h : Q.Valid) : Q.lower ≤ Q.upper := by
  intro i
  exact Int.cast_le (R := ℚ) |>.mp ((h.contains_center i).1.trans (h.contains_center i).2)

theorem Valid.le_rhs (_h : Q.Valid) : Q.upper ≤ I.b :=
  fun _ ↦ min_le_right _ _

theorem Valid.residual (h : Q.Valid) (i : Fin I.m) :
    |(overQ I.A *ᵥ Q.v.val) i - Q.lower i| ≤ ((I.n * Δ : ℕ) : ℚ) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (h.contains_center i).1), sub_le_comm]
  exact Int.le_ceil _

theorem Valid.width (h : Q.Valid) (i : Fin I.m) :
    Q.upper i - Q.lower i ≤ ((2 * I.n * Δ : ℕ) : ℤ) := by
  have hu : (Q.upper i : ℚ) ≤ (overQ I.A *ᵥ Q.v.val) i + ((I.n * Δ : ℕ) : ℚ) :=
    Int.le_floor.mp (min_le_left _ _)
  have he : (Q.upper i : ℚ) - Q.lower i ≤ 2 * ((I.n * Δ : ℕ) : ℚ) := by
    linarith [(abs_le.mp (h.residual i)).2]
  rw [mul_assoc]
  exact_mod_cast he

/-- For integer points this box is exactly the intersection of the original
inequalities with the closed proximity window. -/
theorem allows_iff (Q : Query I Δ) (x : Vec ℤ I.n) :
    (Q.lower ≤ I.A *ᵥ x ∧ I.A *ᵥ x ≤ Q.upper) ↔
    I.A *ᵥ x ≤ I.b ∧
      ∀ i, |(overQ I.A *ᵥ (intVec ℚ x - Q.v.val)) i| ≤ ((I.n * Δ : ℕ) : ℚ) := by
  rw [mulVec_sub, CircuitRows.product]
  simp only [Pi.le_def, lower, upper, Int.ceil_le, le_min_iff, Int.le_floor,
    Pi.sub_apply, intVec, abs_le]
  constructor
  · rintro ⟨hl,hu⟩
    exact ⟨fun i ↦ (hu i).2,fun i ↦ ⟨by linarith [hl i], by linarith [(hu i).1]⟩⟩
  rintro ⟨hb,hd⟩
  exact ⟨fun i ↦ by linarith [(hd i).1],fun i ↦ ⟨by linarith [(hd i).2], hb i⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Window.Query

end

/-!
# Exact recovery from the clipped problem

The direction certifies unboundedness only in combination with a feasible
integer starting point. Thus the feasibility call is essential even if
preprocessing has already found the direction.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Window.Query.Valid

open Matrix Polyhedra IP

variable {I : Instance} {Δ : ℕ} {Q : Query I Δ}

theorem retained (h : Q.Valid) (hx : ∃ x, I.A *ᵥ x ≤ I.b) :
    ∃ z, (Q.lower ≤ I.A *ᵥ z ∧ I.A *ᵥ z ≤ Q.upper) ∧
      ∀ x, I.A *ᵥ x ≤ I.b → Q.f ⬝ᵥ x ≤ Q.f ⬝ᵥ z := by
  obtain ⟨z,hz,ho,hd⟩ := h.nearby hx
  exact ⟨z,(Q.allows_iff z).mpr ⟨hz,hd⟩,ho⟩

theorem feasible_iff (h : Q.Valid) :
    (∃ x, I.A *ᵥ x ≤ I.b) ↔ ∃ z, Q.lower ≤ I.A *ᵥ z ∧ I.A *ᵥ z ≤ Q.upper := by
  constructor
  · intro hx
    obtain ⟨z,hz,_⟩ := h.retained hx
    exact ⟨z,hz⟩
  rintro ⟨z,_,hz⟩
  exact ⟨z,hz.trans h.le_rhs⟩

theorem infeasible (h : Q.Valid)
    (hn : ∀ x, ¬ (Q.lower ≤ I.A *ᵥ x ∧ I.A *ᵥ x ≤ Q.upper)) :
    I.Correct .infeasible := by
  intro x hx
  obtain ⟨z,hz⟩ := h.feasible_iff.mp ⟨x,hx⟩
  exact hn z hz

theorem optimal (h : Q.Valid) {z : Vec ℤ I.n}
    (ho : (Q.lower ≤ I.A *ᵥ z ∧ I.A *ᵥ z ≤ Q.upper) ∧
      ∀ x, Q.lower ≤ I.A *ᵥ x ∧ I.A *ᵥ x ≤ Q.upper → Q.f ⬝ᵥ x ≤ Q.f ⬝ᵥ z) :
    I.Correct (Q.recover (some z)) := by
  have hz := ho.1.2.trans h.le_rhs
  unfold recover
  cases hd : Q.ray with
  | none =>
    refine ⟨hz, fun x hx ↦ ?_⟩
    obtain ⟨y,hy,hm⟩ := h.retained ⟨x,hx⟩
    simpa [f,hd] using (hm x hx).trans (ho.2 y hy)
  | some d =>
    exact ⟨hz,h.improving d hd⟩

theorem correct (h : Q.Valid) {a : Option (Vec ℤ I.n)} (ha : Q.Best a) :
    I.Correct (Q.recover a) := by
  cases a with
  | none => exact h.infeasible ha
  | some z => exact h.optimal (z := z) ha

end GroupOptimization.DeltaModularIP.Shared.Window.Query.Valid

/-!
# The singleton group instance of Paper II, Lemma 11.2

Generalize TrimodularIP.Reduction.Preprocess to a fixed positive bound.
The LP minimizes the negated integer objective. In the unbounded case the
working vertex optimizes zero while the returned ray improves the original
objective. No normalization or change of variables is required.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Window

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open TrimodularIP.Short

variable {I : Instance} {Δ : ℕ}

theorem Query.valid_of_working (Q : Query I Δ) (hΔ : 1 ≤ Δ)
    (hv : WorkingVertex (request I.A I.b I.c) Δ (-intVec ℚ Q.f) Q.v)
    (hd : ∀ d, Q.ray = some d → I.A *ᵥ d ≤ 0 ∧ 0 < I.c ⬝ᵥ d) :
    Q.Valid := by
  refine ⟨hΔ, hv.1, ?_, hd, ?_⟩
  · intro y hy
    have he : ratVec ℝ (-intVec ℚ Q.f) = -intVec ℝ Q.f := by
      ext j
      simp [ratVec, intVec]
    have hm := hv.2.1 y hy
    rw [he, neg_dotProduct, neg_dotProduct, neg_le_neg_iff] at hm
    exact hm
  rintro ⟨x,hx⟩
  obtain ⟨z,hz,ho,hw⟩ := hv.2.2 ⟨x, request_feasible.mpr hx⟩
  refine ⟨z, request_feasible.mp hz, fun y hy ↦ ?_, fun i ↦ ?_⟩
  · have he := ho y (request_feasible.mpr hy)
    change evaluate (-intVec ℚ Q.f) z ≤ evaluate (-intVec ℚ Q.f) y at he
    rw [eval_neg, eval_neg, neg_le_neg_iff] at he
    exact_mod_cast he
  · have he := hw i
    change |(overQ I.A *ᵥ (intVec ℚ z - Q.v.val)) i| ≤ (((I.n + 1 - 1)*Δ:ℕ):ℚ) at he
    simpa using he

/-- The actual output encodings of the Paper II routine. -/
inductive Prepared (I : Instance) (Δ : ℕ) : Value → Prop
  | infeasible (h : I.Correct .infeasible) :
    Prepared I Δ (.pair (LinearReply.infeasible (n := I.n)).encode (.bit false))
  | optimal (x v : Fractions I.n) (h : (Query.mk (I := I) (Δ := Δ) v none).Valid) :
    Prepared I Δ (.pair (LinearReply.optimal x).encode (.fractions v))
  | unbounded (x y v : Fractions I.n) (d : Vec ℤ I.n)
      (h : (Query.mk (I := I) (Δ := Δ) v (some d)).Valid) :
    Prepared I Δ (.pair (LinearReply.unbounded x y d).encode (.fractions v))

theorem prepare (hΔ : 1 ≤ Δ) :
    ∃ (q : ICode) (d e : ℕ), ∀ I : Instance, I.Promised Δ →
      Runs q d e (I.m + I.n + 1) (request I.A I.b I.c).input (Prepared I Δ) := by
  obtain ⟨q,hq⟩ := proximityInColumnSpace Δ hΔ
  obtain ⟨d,e,he⟩ := hq Unit
  refine ⟨q,d,e,?_⟩
  intro I hI
  obtain ⟨t,out,h₁,h₂,h₃,h₄,a,ha,hb⟩ := he (request I.A I.b I.c) (AddEquiv.refl _)
    hI.1 hI.rankMinors
  refine ⟨t,out,h₁,h₂,h₃,h₄,?_⟩
  rcases hb with ⟨rfl,rfl⟩|⟨v,rfl,hv⟩
  · exact .infeasible (no_integer ha)
  cases a with
  | infeasible =>
    have hh := LP.real_feasible (A := I.A) hv.1.1
    rw [LP.cast_int] at hh
    exact (ha _ hh).elim
  | optimal x =>
    change WorkingVertex (request I.A I.b I.c) Δ (integers (-I.c)).val v at hv
    rw [neg_val] at hv
    exact .optimal x v (Query.valid_of_working _ hΔ hv (by simp))
  | unbounded x y d =>
    have h0 : WorkingVertex (request I.A I.b I.c) Δ (-intVec ℚ (0 : Vec ℤ I.n)) v := by
      have he0 : -intVec ℚ (0 : Vec ℤ I.n) = 0 := by ext; simp
      rw [he0]
      exact hv
    obtain ⟨hz,hc⟩ := integral_improvement (A := I.A) (b := I.b)
      (c := (integers (-I.c)).val) (d := d) ha.1 ha.2.2.2.1
    rw [neg_val,eval_neg,neg_lt_zero] at hc
    refine .unbounded x y v d (Query.valid_of_working _ hΔ h0 ?_)
    intro w hw
    cases Option.some.inj hw
    exact ⟨hz, by exact_mod_cast hc⟩

end GroupOptimization.DeltaModularIP.Shared.Window

end

/-!
# The charged rounding step

Use the common positive denominator of the vertex coordinates. The
integer quotient of a negated numerator supplies the negated ceiling,
including for negative values. Paper II's bounded-index conversion is
used only after subtracting the endpoints.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Window.Query

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program TrimodularIP.Short.Translation

variable {Δ : ℕ}

section

variable {I : Instance} (Q : Query I Δ)

theorem lower_eq (i : Fin I.m) :
    Q.lower i = - ((-imageNum I.A Q.v i) / (factor Q.v : ℤ)) - (I.n * Δ : ℕ) := by
  have hr : ((I.n * Δ : ℕ) : ℚ) = (((I.n * Δ : ℕ) : ℤ) : ℚ) := by simp
  rw [lower, hr, Int.ceil_sub_intCast, ← image_eq]
  have hf : ⌊-((imageNum I.A Q.v i : ℚ) / factor Q.v)⌋ =
      -⌈(imageNum I.A Q.v i : ℚ) / factor Q.v⌉ := Int.floor_neg
  rw [← neg_div, Int.floor_div_natCast, ← Int.cast_neg, Int.floor_intCast] at hf
  omega

theorem upper_eq (i : Fin I.m) :
    Q.upper i = min (imageNum I.A Q.v i / (factor Q.v : ℤ) + (I.n * Δ : ℕ)) (I.b i) := by
  have hr : ((I.n * Δ : ℕ) : ℚ) = (((I.n * Δ : ℕ) : ℤ) : ℚ) := by simp
  rw [upper, hr, Int.floor_add_intCast, ← image_eq, Int.floor_div_natCast, Int.floor_intCast]

end

variable {Ω : Type} {E : Env Ω} {I : Ω → Instance} {Q : ∀ i, Query (I i) Δ}

theorem lowerCode (hn : SP E (fun i ↦ .idx (I i).n))
    (ha : SP E (fun i ↦ .integerVector
      (divide (-imageNum (I i).A (Q i).v) (factor (Q i).v)))) :
    SP E (fun i ↦ .integerVector (Q i).lower) := by
  have hr := (hn.mul (Run.const E Δ)).castQ
  refine ha.len.vector fun _ t hj ↦ ?_
  exact (((ha.pull t).entry hj).negQ.subQ (hr.pull t)).congr fun _ ↦ by simp [lower_eq,divide]

theorem upperCode (hn : SP E (fun i ↦ .idx (I i).n))
    (ha : SP E (fun i ↦ .integerVector
      (divide (imageNum (I i).A (Q i).v) (factor (Q i).v))))
    (hb : SP E (fun i ↦ .integerVector (I i).b)) :
    SP E (fun i ↦ .integerVector (Q i).upper) := by
  have hr := (hn.mul (Run.const E Δ)).castQ
  refine ha.len.vector fun _ t hj ↦ ?_
  have hs := ((ha.pull t).entry hj).addQ (hr.pull t)
  exact (hs.minQ ((hb.pull t).entry hj)).congr fun _ ↦ by simp [upper_eq,divide]

theorem endpointsAct (u : Act E (fun _ ↦ Seed.seed true))
    (hm : Act E (fun i ↦ .integerMatrix (I i).A))
    (hb : Act E (fun i ↦ .integerVector (I i).b))
    (hv : Act E (fun i ↦ .fractions (Q i).v))
    (h : ∀ i, (Q i).Valid) :
    Act E (fun i ↦ .pair (.integerVector (Q i).lower) (.pair (.integerVector (Q i).upper)
      (.indices fun j ↦ ((Q i).upper j - (Q i).lower j).toNat))) := by
  have hn := hv.fst.len
  have hq := computeAct u (hm.pair hv) (fun _ hs x ↦
    imagesCode (v := fun i ↦ (Q i).v) hs x.fst x.snd)
  have hl := mapAct u (hn.pair hq.fst) (fun _ x ↦ lowerCode (Q := Q) x.fst x.snd)
  have hh := mapAct u (hn.pair (hq.snd.pair hb)) (fun _ x ↦
    upperCode (Q := Q) x.fst x.snd.fst x.snd.snd)
  refine hl.pair (hh.pair (mapAct u (hl.pair (hh.pair hn)) fun D x ↦ ?_))
  exact widthsCode x.fst x.snd.fst (((Run.const D 2).mul x.snd.snd).mul (Run.const D Δ))
    fun i j ↦ Int.toNat_le.mpr ((h i).width j)

end GroupOptimization.DeltaModularIP.Shared.Window.Query

end

/-!
# Constructing the box after a feasible LP reply

The existing trimodular status decoder only reads the LP tag, ray and
vertex. Its working-cost branch also works for an arbitrary determinant
bound and the original integer objective.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Window

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program TrimodularIP.Short.Translation

variable {Δ : ℕ}

section

variable {I : Instance} {x : Value}

theorem Prepared.status_eq (h : Prepared I Δ x) :
    ∃ y z, x = .pair (.pair (.idx (status x)) y) z := by
  cases h <;> exact ⟨_,_,rfl⟩

theorem Prepared.inactive (h : Prepared I Δ x) (he : status x = 0) :
    I.Correct .infeasible := by
  cases h with
  | infeasible h => exact h
  | optimal | unbounded => cases he

theorem Prepared.active (h : Prepared I Δ x) (he : status x ≠ 0) :
    ∃ (y z : Value) (Q : Query I Δ), x = activeReply y z Q.ray Q.v ∧ Q.Valid := by
  cases h with
  | infeasible => exact (he rfl).elim
  | optimal x v hv => exact ⟨.fractions x,.bit false,⟨v,none⟩,rfl,hv⟩
  | unbounded x y v d hv => exact ⟨.fractions x,.fractions y,⟨v,some d⟩,rfl,hv⟩

theorem Query.vector_eq {n : ℕ} (a : Option (Vec ℤ n)) :
    vectorReply a = Query.vector a := by
  cases a <;> rfl

end

variable {Ω : Type} {E : Env Ω} {I : Ω → Instance} {x : Ω → Value}

/-- Build the singleton-labelled input with negated cost and unit denominators,
then charge the Paper II subroutine at dimension m + n + 1. -/
theorem prepareAct (hΔ : 1 ≤ Δ) (u : Act E (fun _ ↦ Seed.seed true))
    (arg : Act E (fun i ↦ (I i).input)) (hI : ∀ i, (I i).Promised Δ) :
    Computes E (fun i ↦ Prepared (I i) Δ) := by
  have req := TrimodularIP.Short.Basis.requestAct u arg.fst arg.snd.fst arg.snd.snd
  have sz := ((indexBound arg.fst.len).add (indexBound arg.snd.snd.len)).add (.const 1)
  obtain ⟨q,d,e,run⟩ := prepare hΔ
  exact subroutine req sz fun i ↦ run (I i) (hI i)

/-- Include the vertex, optional direction, working objective, endpoints
and widths in the data available to the next program. -/
theorem activeAct (u : Act E (fun _ ↦ Seed.seed true))
    (arg : Act E (fun i ↦ (I i).input)) (hx : Act E x)
    (hp : ∀ i, Prepared (I i) Δ (x i)) (he : ∀ i, status (x i) ≠ 0) :
    ∃ Q : ∀ i, Query (I i) Δ, Act E (fun i ↦ (Q i).input) ∧ ∀ i, (Q i).Valid := by
  choose y z Q eq valid using fun i ↦ (hp i).active (he i)
  have hr := actCongr hx eq
  have hd := mapAct u (hr.pair arg.snd.snd) fun _ h ↦
    activeCode (d := fun i ↦ (Q i).ray) (v := fun i ↦ (Q i).v) (y := y) (z := z) h.fst h.snd
  have ray := actCongr hd.fst (fun i ↦ Query.vector_eq (Q i).ray)
  have box := Query.endpointsAct (Q := Q) u arg.fst arg.snd.fst hr.snd valid
  exact ⟨Q,hr.snd.pair (ray.pair (hd.snd.pair box)),valid⟩

end GroupOptimization.DeltaModularIP.Shared.Window

end

import GroupOptimization.DeltaModularIP.Shared.Gain.FiberCode
import GroupOptimization.GroupConstrainedIP.Lemmas.BoundedTUProblem
import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Replies

/-! # Integral primal and dual certificates at independent scales -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.FiniteLP

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

structure Problem (I J : Type) where
  A : Matrix I J ℤ
  b : I → ℤ
  c : J → ℤ

variable (P : Problem I J)

def Problem.Ok : Prop :=
  (∃ x : J → ℚ, P.A.map (Int.castRingHom ℚ) *ᵥ x ≤ (fun i ↦ (P.b i : ℚ))) ∧
  ∀ z : J → ℚ, P.A.map (Int.castRingHom ℚ) *ᵥ z ≤ 0 →
    (fun j ↦ (P.c j : ℚ)) ⬝ᵥ z ≤ 0

def Problem.Small (B : ℕ) := ∀ i j, (P.A i j).natAbs.size ≤ B

structure Witness (I J : Type) where
  p : ℕ
  q : ℕ
  x : J → ℤ
  y : I → ℤ

structure Problem.Cert (Z : Witness I J) : Prop where
  pos : 0 < Z.p
  denom : 0 < Z.q
  primal : P.A *ᵥ Z.x ≤ (Z.p : ℤ) • P.b
  nonneg : 0 ≤ Z.y
  dual : P.Aᵀ *ᵥ Z.y = (Z.q : ℤ) • P.c
  tight : (Z.q : ℤ) * (P.c ⬝ᵥ Z.x) = (Z.p : ℤ) * (P.b ⬝ᵥ Z.y)

variable {m n : ℕ}

def Problem.input (D : Problem (Fin m) (Fin n)) : Value :=
  .pair (.pair (.idx 1) (.rat 1))
    (.pair (.integerMatrix D.A) (.pair (.integerVector D.b) (.integerVector D.c)))

def Witness.output (Z : Witness (Fin m) (Fin n)) : Value :=
  .pair (.pair (.rat Z.p) (.integerVector Z.x))
    (.pair (.rat Z.q) (.integerVector Z.y))

end GroupOptimization.DeltaModularIP.Shared.FiniteLP

end

/-! # Clearing both optimal solutions

The product of the denominators in each array gives its own positive
scale. Equality of the two rational objectives becomes an integral
identity after multiplying by both scales.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.FiniteLP

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM.Machine Gain.PriceLP

variable {m n : ℕ}

def witness (x : Fractions n) (y : Fractions m) : Witness (Fin m) (Fin n) :=
  ⟨factor x, factor y, clearVec x, clearVec y⟩

private theorem dot_clear (c : Vec ℤ n) (x : Fractions n) :
    ((c ⬝ᵥ clearVec x : ℤ) : ℚ) = (factor x : ℚ) * (intVec ℚ c ⬝ᵥ x.val) := by
  rw [← smul_eq_mul, ← dotProduct_smul, ← cleared]
  simp [dotProduct, intVec]

theorem certify (P : Problem (Fin m) (Fin n)) (x : Fractions n) (y : Fractions m)
    (pr : overQ P.A *ᵥ x.val ≤ intVec ℚ P.b) (nn : 0 ≤ y.val)
    (du : (overQ P.A)ᵀ *ᵥ y.val = intVec ℚ P.c)
    (eq : intVec ℚ P.c ⬝ᵥ x.val = intVec ℚ P.b ⬝ᵥ y.val) :
    P.Cert (witness x y) := by
  refine ⟨positive x, positive y, ?_, ?_, ?_, ?_⟩
  · intro i
    have h := castVec P.A (clearVec x)
    rw [cleared, mulVec_smul] at h
    have hi := (congrFun h i).trans_le (mul_le_mul_of_nonneg_left (pr i) (posQ x).le)
    change ((P.A *ᵥ clearVec x) i : ℚ) ≤ (factor x : ℚ) * (P.b i : ℚ) at hi
    change (P.A *ᵥ clearVec x) i ≤ (factor x : ℤ) * P.b i
    exact_mod_cast hi
  · intro i
    have hi : 0 ≤ (clearVec y i : ℚ) :=
      (mul_nonneg (posQ y).le (nn i)).trans_eq (congrFun (cleared y) i).symm
    change 0 ≤ clearVec y i
    exact_mod_cast hi
  · have h := castVec P.Aᵀ (clearVec y)
    rw [cleared, mulVec_smul, show overQ P.Aᵀ = (overQ P.A)ᵀ from rfl, du] at h
    funext j
    have hj : ((P.Aᵀ *ᵥ clearVec y) j : ℚ) = (factor y : ℚ) * (P.c j : ℚ) := congrFun h j
    change (P.Aᵀ *ᵥ clearVec y) j = (factor y : ℤ) * P.c j
    exact_mod_cast hj
  · have h : (factor y : ℚ) * ((P.c ⬝ᵥ clearVec x : ℤ) : ℚ) =
        (factor x : ℚ) * ((P.b ⬝ᵥ clearVec y : ℤ) : ℚ) := by
      rw [dot_clear, dot_clear, eq, mul_left_comm]
    unfold witness
    exact_mod_cast h

theorem decode (P : Problem (Fin m) (Fin n)) (ok : P.Ok) {out : Value}
    (h : LPReply P.A (rhs P.b).val (rhs P.c).val out) :
    ∃ (x : Fractions n) (y : Fractions m),
      out = .pair (.pair (.bit true) (.bit true)) (.pair (.fractions x) (.fractions y)) ∧
      P.Cert (witness x y) := by
  rw [rhs_val, rhs_val] at h
  rcases h with ⟨_,_,hf⟩ | ⟨_,z,_,_,hz,hp⟩ | ⟨x,y,he,pr,nn,du,eq,_⟩
  · exact (noPoint hf ok.1).elim
  · exact (hp.not_ge (ok.2 z.val hz)).elim
  exact ⟨x,y,he,certify P x y pr nn du eq⟩

end GroupOptimization.DeltaModularIP.Shared.FiniteLP

end

/-! # A timed program for finite rational linear optima

For each fixed entry bound the program supplies unit denominators to
Paper II's LP routine and clears the two optimal arrays separately.
Both dimensions are read from the vectors, including for empty matrices.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.FiniteLP

open Polyhedra GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program Gain.PriceLP

private structure Request (B : ℕ) where
  m : ℕ
  n : ℕ
  P : Problem (Fin m) (Fin n)
  small : P.Small B
  ok : P.Ok

namespace Request

variable {B : ℕ}

private def size (i : Request B) := i.m + i.n
private def src (i : Request B) := i.P.input
private def accept (i : Request B) (out : Value) := ∃ Z, i.P.Cert Z ∧ out = Z.output

private theorem words : Time (size (B := B)) (fun i ↦ i.src.words) := by
  have hm : Time (size (B := B)) m := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hn : Time (size (B := B)) n := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have seed : Time (size (B := B)) (fun _ ↦ 4) := .const 4
  have row := (hn.add hn).add (.const 1)
  have mat := ((hm.mul row).add hm).add (.const 1)
  have rhs := (hm.add hm).add (.const 1)
  simp only [src, Problem.input, Value.integerMatrix, Value.words, Value.integerVector,
    Value.rats_words, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact (seed.add ((mat.add ((rhs.add row).add (.const 1))).add (.const 1))).add (.const 1)

private theorem solve {E : Env (Request B)} (arg : Act E src) : Computes E accept := by
  have seed : Act E (fun _ ↦ Seed.seed true) := arg.fst
  have bound : Act E (fun _ ↦ .idx B) := mapAct seed seed fun D _ ↦ Run.const D B
  have hb := arg.snd.snd.fst
  have hc := arg.snd.snd.snd
  have dim := ((indexBound hb.len).add (indexBound hc.len)).add (.const B)
  have input := bound.pair (arg.snd.fst.pair ((rhsAct seed hb).pair (rhsAct seed hc)))
  obtain ⟨code,d,e,run⟩ := linearProgramming
  obtain ⟨out,ho,reply⟩ := subroutine input dim fun i ↦
    run i.m i.n B i.P.A (rhs i.P.b) (rhs i.P.c) i.small
  choose x y he cert using fun i ↦ decode i.P i.ok (reply i)
  have pair := (actCongr ho he).snd
  have primal := priceAct (v := x) seed pair.fst
  have dual := priceAct (v := y) seed pair.snd
  refine ⟨_, primal.pair dual, fun i ↦ ⟨witness (x i) (y i), cert i, ?_⟩⟩
  simp [witness, Witness.output, price, Gain.Price.encode]

end Request

open GroupOptimization.DeltaModularIP.Shared.FiniteLP.Request

theorem program :
    open Finset Matrix Module in
    open scoped Classical in
    ∀ B : ℕ, ∃ (code : ICode) (d e : ℕ),
      ∀ {m n : ℕ} (P : Problem (Fin m) (Fin n)), P.Small B → P.Ok →
        Runs code d e (m+n) P.input fun out ↦ ∃ Z, P.Cert Z ∧ out = Z.output := by
  intro B
  let E := make size src (words (B := B))
  have arg : Act E src := Act.arg _ rfl
  obtain ⟨out,ho,ok⟩ := solve arg
  obtain ⟨code,d,e,run⟩ :=
    Act.finish (N := size) (src := src) (h := words) (accept := accept) ho ok
  exact ⟨code,d,e,fun {m n} P small valid ↦ run ⟨m,n,P,small,valid⟩⟩

end GroupOptimization.DeltaModularIP.Shared.FiniteLP

end

/-! # Optimizing when the polyhedron may be empty -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.FiniteLP

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {I J : Type} [Fintype J]

def Problem.holds (P : Problem I J) (x : J → ℚ) :=
  P.A.map (Int.castRingHom ℚ) *ᵥ x ≤ (fun i ↦ (P.b i : ℚ))

def Problem.maximizes (P : Problem I J) (x : J → ℚ) :=
  P.holds x ∧ ∀ y, P.holds y → (fun j ↦ (P.c j : ℚ)) ⬝ᵥ y ≤ (fun j ↦ (P.c j : ℚ)) ⬝ᵥ x

def Problem.noRay (P : Problem I J) :=
  ∀ z : J → ℚ, P.A.map (Int.castRingHom ℚ) *ᵥ z ≤ 0 → (fun j ↦ (P.c j : ℚ)) ⬝ᵥ z ≤ 0

end GroupOptimization.DeltaModularIP.Shared.FiniteLP

end

/-! # Optimization allowing an empty feasible set

The no-ray hypothesis excludes the unbounded reply. Only the feasible
branch clears primal denominators. On a Farkas reply the program supplies
the zero vector with denominator one, using the length of the objective.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.FiniteLP

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program Gain.PriceLP

private structure OptionalRequest (B : ℕ) where
  m : ℕ
  n : ℕ
  P : Problem (Fin m) (Fin n)
  small : P.Small B
  ray : P.noRay

namespace OptionalRequest

variable {B : ℕ}

private def src (i : OptionalRequest B) := i.P.input
private def size (i : OptionalRequest B) := Gain.cost i.src

private def accept (i : OptionalRequest B) (out : Value) :=
  ∃ (p : ℕ) (x : Fin i.n → ℤ), 0 < p ∧
    ((∃ y, i.P.holds y) → i.P.maximizes (fun j ↦ (x j : ℚ) / (p : ℚ))) ∧
    out = .pair (.rat p) (.integerVector x)

private theorem status (i : OptionalRequest B) {out : Value}
    (h : LPReply i.P.A (rhs i.P.b).val (rhs i.P.c).val out) :
    ∃ (tag : Bool) (payload : Value),
      out = .pair (.pair (.bit tag) (.bit tag)) payload ∧
      (tag = true → ∃ (x : Fractions i.n) (rest : Value),
        payload = .pair (.fractions x) rest ∧ i.P.maximizes x.val) ∧
      (tag ≠ true → ¬ ∃ y, i.P.holds y) := by
  rw [rhs_val, rhs_val] at h
  rcases h with ⟨_,he,hf⟩ | ⟨_,z,_,_,hz,hp⟩ | ⟨x,y,he,pr,nn,du,eq,_⟩
  · exact ⟨false, _, he, by simp, fun _ ↦ noPoint hf⟩
  · exact (hp.not_ge (i.ray z.val hz)).elim
  refine ⟨true, _, he, fun _ ↦ ⟨x, .fractions y, rfl, pr, ?_⟩, by simp⟩
  intro w hw
  change overQ i.P.A *ᵥ w ≤ intVec ℚ i.P.b at hw
  have le := dotProduct_le_dotProduct_of_nonneg_right hw nn
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, du, ← eq] at le
  exact le

private theorem solve {E : Env (OptionalRequest B)} (arg : Act E src) :
    Computes E accept := by
  have seed : Act E (fun _ ↦ Seed.seed true) := arg.fst
  have bound : Act E (fun _ ↦ .idx B) := mapAct seed seed fun D _ ↦ Run.const D B
  have hb := arg.snd.snd.fst
  have hc := arg.snd.snd.snd
  have dim := ((indexBound hb.len).add (indexBound hc.len)).add (.const B)
  have input := bound.pair (arg.snd.fst.pair ((rhsAct seed hb).pair (rhsAct seed hc)))
  obtain ⟨code,d,e,run⟩ := linearProgramming
  obtain ⟨out,ho,reply⟩ := subroutine input dim fun i ↦
    run i.m i.n B i.P.A (rhs i.P.b) (rhs i.P.c) i.small
  choose tag payload he yes no using fun i ↦ status i (reply i)
  have data := actCongr ho he
  let C := fun i ↦ tag i = true
  have test : Act E (fun i ↦ .bit (decide (C i))) :=
    actCongr data.fst.fst fun i ↦ by simp [C]
  refine branchAct (C := C) test ?_ ?_
  · choose x rest hx best using fun i : {i // C i} ↦ yes i.val i.property
    have point := (actCongr (actOn data.snd C) hx).fst
    have enc := priceAct (v := x) (actOn seed C) point
    refine ⟨_, enc, fun i ↦ ⟨factor (x i), clearVec (x i), positive (x i), fun _ ↦ ?_, ?_⟩⟩
    · have val : (fun j ↦ (clearVec (x i) j : ℚ) / (factor (x i) : ℚ)) =
          (price (x i)).val := by
        funext j
        simp [Gain.Price.val, price]
      rw [val, price_val]
      exact best i
    simp [price, Gain.Price.encode]
  have zero := zeroAct (actOn seed (fun i ↦ ¬ C i)) (actOn hc.len (fun i ↦ ¬ C i))
  refine ⟨_, zero, fun i ↦ ⟨1, 0, Nat.one_pos, fun h ↦ (no i.val i.property h).elim, ?_⟩⟩
  simp [Gain.Price.encode]

end OptionalRequest

open OptionalRequest

/-- A point is required only if feasible. A single positive denominator covers every coordinate. -/
theorem optional :
    open Finset Module in
    open scoped Classical in
    ∀ B : ℕ, ∃ (code : ICode) (d e : ℕ),
      ∀ {m n : ℕ} (P : Problem (Fin m) (Fin n)), P.Small B → P.noRay →
        Runs code d e (Gain.cost P.input) P.input fun out ↦
          ∃ (p : ℕ) (x : Fin n → ℤ), 0 < p ∧
            ((∃ y, P.holds y) → P.maximizes (fun j ↦ (x j : ℚ) / (p : ℚ))) ∧
            out = .pair (.rat p) (.integerVector x) := by
  intro B
  have words : Time (size (B := B)) (fun i ↦ i.src.words) :=
    Small.base.mono fun _ ↦ Nat.le_add_right ..
  let E := make size src words
  have arg : Act E src := Act.arg _ rfl
  obtain ⟨out,ho,ok⟩ := solve arg
  obtain ⟨code,d,e,run⟩ :=
    Act.finish (N := size) (src := src) (h := words) (accept := accept) ho ok
  exact ⟨code,d,e,fun {m n} P small ray ↦ run ⟨m,n,P,small,ray⟩⟩

end GroupOptimization.DeltaModularIP.Shared.FiniteLP

end

/-! # Certificates on arbitrary finite index types

Number the constraints and variables independently. The integer
primal and dual scales stay fixed when pulling the answer back.
Each numbered matrix supplies its own finite coefficient bound.
-/

namespace GroupOptimization.DeltaModularIP.Shared.FiniteLP

open Finset Matrix

variable {I J : Type} {m n : ℕ}

def Problem.reindex (P : Problem I J) (e : Fin m ≃ I) (f : Fin n ≃ J) :
    Problem (Fin m) (Fin n) :=
  ⟨P.A.submatrix e f, P.b ∘ e, P.c ∘ f⟩

def Witness.reindex (Z : Witness (Fin m) (Fin n)) (e : Fin m ≃ I) (f : Fin n ≃ J) :
    Witness I J :=
  ⟨Z.p, Z.q, Z.x ∘ f.symm, Z.y ∘ e.symm⟩

variable [Fintype J] {P : Problem I J}

private theorem transfer {R : Type} [Semiring R] (f : Fin n ≃ J)
    (a : J → R) (x : Fin n → R) :
    (a ∘ f) ⬝ᵥ x = a ⬝ᵥ (x ∘ f.symm) := by
  unfold dotProduct
  exact Fintype.sum_equiv f _ _ fun i ↦ by simp

theorem Problem.Ok.reindex (h : P.Ok) (e : Fin m ≃ I) (f : Fin n ≃ J) :
    (P.reindex e f).Ok := by
  obtain ⟨⟨x, feasible⟩, bounded⟩ := h
  constructor
  · refine ⟨x ∘ f, fun i ↦ ?_⟩
    exact (f.sum_comp (fun j ↦ (P.A (e i) j : ℚ) * x j)).trans_le (feasible (e i))
  intro z recession
  apply (transfer f (fun j ↦ (P.c j : ℚ)) z).trans_le
  apply bounded
  intro i
  obtain ⟨k, rfl⟩ := e.surjective i
  exact (transfer f (fun j ↦ (P.A (e k) j : ℚ)) z).symm.trans_le (recession k)

theorem Problem.unindex [Fintype I] (e : Fin m ≃ I) (f : Fin n ≃ J) {Z : Witness (Fin m) (Fin n)}
    (h : (P.reindex e f).Cert Z) : P.Cert (Z.reindex e f) := by
  refine ⟨h.pos, h.denom, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨k, rfl⟩ := e.surjective i
    exact (transfer f (P.A (e k)) Z.x).symm.trans_le (h.primal k)
  · exact fun i ↦ h.nonneg (e.symm i)
  · funext j
    obtain ⟨k, rfl⟩ := f.surjective j
    exact (transfer e (P.Aᵀ (f k)) Z.y).symm.trans (congrFun h.dual k)
  change (Z.q : ℤ) * (P.c ⬝ᵥ (Z.x ∘ f.symm)) = (Z.p : ℤ) * (P.b ⬝ᵥ (Z.y ∘ e.symm))
  rw [← transfer, ← transfer]
  exact h.tight

theorem optimalPairOfProgram : (
    open Module GroupSFM GroupSFM.Machine GroupConstrainedIP in
    open scoped Classical in
    ∀ B : ℕ, ∃ (code : ICode) (d e : ℕ),
      ∀ {m n : ℕ} (P : Problem (Fin m) (Fin n)), P.Small B → P.Ok →
        Runs code d e (m+n) P.input fun out ↦ ∃ Z, P.Cert Z ∧ out = Z.output) → (
    open Module GroupSFM GroupSFM.Machine GroupConstrainedIP in
    open scoped Classical in
    ∀ {I J : Type} [Fintype I] [Fintype J] (P : Problem I J),
      P.Ok → ∃ Z, P.Cert Z) := by
  intro program I J _ _ P ok
  let e := (Fintype.equivFin I).symm
  let f := (Fintype.equivFin J).symm
  let Q := P.reindex e f
  let B := univ.sup fun i ↦ univ.sup fun j ↦ (Q.A i j).natAbs.size
  have small : Q.Small B := by
    intro i j
    exact (le_sup (f := fun j ↦ (Q.A i j).natAbs.size) (mem_univ j)).trans
      (le_sup (f := fun i ↦ univ.sup fun j ↦ (Q.A i j).natAbs.size) (mem_univ i))
  obtain ⟨_, _, _, run⟩ := program B
  obtain ⟨_, _, _, _, _, _, Z, cert, _⟩ := run Q small (ok.reindex e f)
  exact ⟨Z.reindex e f, Problem.unindex e f cert⟩

end GroupOptimization.DeltaModularIP.Shared.FiniteLP

/-! # Witnesses for linear programs on arbitrary finite index sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.FiniteLP

open Finset Matrix
open scoped Classical

theorem optimalPair :
    open Module GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {I J : Type} [Fintype I] [Fintype J] (P : Problem I J),
      P.Ok → ∃ Z, P.Cert Z := optimalPairOfProgram program

end GroupOptimization.DeltaModularIP.Shared.FiniteLP

end

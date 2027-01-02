import Challenges.GroupConstrainedIP.MinorSets
import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Contract
import GroupOptimization.GroupConstrainedIP.EquationsWithVariableBounds
import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowBase
import GroupOptimization.GroupConstrainedIP.Programs.MatrixBounds
import TrimodularIP.Compression.Dialogue
import TrimodularIP.SingleCall.Branch

/-! # Polynomial binary optimization under two structural promises

We use the equation format of Paper II. Its objective is minimized, so a
maximization reduction passes negated coefficients. The addition table,
labels, target and pins are input. The two structural witnesses are not.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Pricing

open Polyhedra IP GroupConstrainedIP GroupSFM.Machine

/-- Optional pins, including a pin to one. -/
def BinaryBounds (J : Center.Data) : Prop :=
  ∀ j, (J.sys.lower j = some 0 ∧ J.sys.upper j = some 1) ∨
    (J.sys.lower j = some 0 ∧ J.sys.upper j = some 0) ∨
    (J.sys.lower j = some 1 ∧ J.sys.upper j = some 1)

/-- The equation rows must be independent. Both the cap and the binary
comparison concern their row space before imposing pins. -/
structure Eligible (D g a : ℕ) (J : Center.Data) : Prop where
  full : LinearIndependent ℚ (overQ J.sys.T).row
  cap : Cap.AtMost (Cap.rowSpace J.sys.T) D
  near : d₂ (Cap.rowSpace J.sys.T) ≤ a
  order : J.L.m ≤ g
  pins : BinaryBounds J
  integral : ∀ j, J.c.den j = 1

/-- Only the inner problem may use the width of a register in the time bound.
This matches the binary-time convention of the trimodular unit-box solver. -/
def BinarySolverAt (D g a : ℕ) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ J : Center.Data, Eligible D g a J →
    Solves q d e (J.size + J.input.width) J.input J.problem.Correct

def BinarySolver : Prop :=
  ∀ D g : ℕ, 1 ≤ D → 1 ≤ g → ∀ a : ℕ, BinarySolverAt D g a

/-- A preliminary computation may determine the final answer on its own. -/
def message : Option Center.Data → Value
  | none => noResult
  | some J => withResult J.input

def reply : Option Center.Data → Value → Prop
  | none => fun v ↦ v = noResult
  | some J => fun v ↦ ∃ z, v = .ipAnswer z ∧ J.problem.Correct z

def fits (D g a b : ℕ) : Option Center.Data → Prop
  | none => True
  | some J => Eligible D g a J ∧ J.size + J.input.width ≤ b

/-- The first program asks at most one short question. The second must work
for every correct answer, using only that answer and the original input.
The size **and** width of the question are bounded in terms of dimensions
alone. The nonconstructive choice of a question is tied to the first
program's actual output. -/
def ShortReductionAt (Δ a : ℕ) : Prop :=
  ∃ (pre post : ICode) (d e d' e' k : ℕ),
    ∀ I : Shared.Instance, I.Promised Δ → d₂ I.kernel ≤ a →
      ∃ Q : Option Center.Data, fits Δ Δ a ((I.m + I.n + 2)^k) Q ∧
        Runs pre d e (I.m + I.n) I.input (fun v ↦ v = message Q) ∧
        ∀ v, reply Q v → Solves post d' e' (I.m + I.n) (.pair I.input v) I.Correct

end GroupOptimization.DeltaModularIP.Shared.Pricing

end

/-!
# Pricing with small displayed coefficients

The cap is insensitive to invertible row operations. Coefficient size is
a separate restriction on the actual input. Neither a change of basis nor
a comparison space is supplied to the solver.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Pricing

open GroupSFM GroupSFM.Machine GroupConstrainedIP

structure ShortInput (D k : ℕ) (J : Center.Data) : Prop where
  entry : ∀ i j, |J.sys.T i j| ≤ ((D.factorial * D : ℕ) : ℤ)
  demand : ∀ i, |J.sys.b i| ≤ ((J.n * (D.factorial * D) : ℕ) : ℤ)
  price : (Value.fractions J.c).width ≤ (J.n + 2)^k

/-- Each fixed cost-width degree allows its own solver. -/
def NarrowAt (D g a : ℕ) : Prop :=
  ∀ k : ℕ, ∃ (q : ICode) (d e : ℕ), ∀ J : Center.Data,
    Eligible D g a J → ShortInput D k J →
      Solves q d e (J.size + J.input.width) J.input J.problem.Correct

/-- All displayed entries, demands and prices are unrestricted in size.
The width bound for intermediate registers still includes the actual input. -/
def StrongAt (D g a : ℕ) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ J : Center.Data, Eligible D g a J →
    Solves q d e J.size J.input J.problem.Correct

end GroupOptimization.DeltaModularIP.Shared.Pricing

/-! # Binary pricing with arbitrary integral weights

For the replicated query we may postpone objective
compression until after replication. The running time below can depend on
the width of the equations and box, independently of the objective width.
The bound on intermediate registers still charges the full input.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Pricing

open GroupConstrainedIP GroupSFM.Machine

/-- Input of the binary problem with the objective arrays omitted. -/
def nonobjective (J : Center.Data) : Value :=
  .pair J.L.input (.pair (.integerMatrix J.sys.T) (.pair (.integerVector J.sys.b)
    (.pair (.ends J.sys.lower) (.ends J.sys.upper))))

end GroupOptimization.DeltaModularIP.Shared.Pricing

/-! # Order preservation on the entire binary box

Apply the trimodular Frank–Tardos program to the integral numerators with
cutoff one greater than the number of binary variables. This allows the
original prices to be replicated first. No price
bound for the earlier lattice or interval calculations is needed here.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Pricing

open Matrix IP TrimodularIP.PriceReduction

variable {D g a n : ℕ} {J : Center.Data}

/-- Only the numerator array changes on an eligible instance. -/
def weights (w : Fin n → ℤ) : Fin n → ℤ :=
  if n = 0 then w else rounded w (n + 1)

theorem weights_spec (w : Fin n → ℤ) :
    (∀ j, ((weights w) j).natAbs.size ≤
      OAI.Optimization.LinearProgramming.Lattice.radixWidth n (n + 1) * n) ∧
      TrimodularIP.Short.Preserves w (weights w) (n + 1) := by
  cases n with
  | zero => exact ⟨fun j ↦ Fin.elim0 j, fun _ _ ↦ Iff.rfl⟩
  | succ n =>
    rw [weights, ite_eq_right (Nat.succ_ne_zero _)]
    have h := rounded_spec w (Nat.succ_pos n) (Nat.succ_pos (n + 1))
    exact ⟨fun j ↦ Nat.size_le.mpr (h.1 j), h.2⟩

/-- Same equations, box, addition table, labelling and target. -/
abbrev compress (J : Center.Data) : Center.Data :=
  { J with c := ⟨weights J.c.num, fun _ ↦ 1, fun _ ↦ by decide⟩ }

theorem Eligible.compress (h : Eligible D g a J) : Eligible D g a (compress J) :=
  ⟨h.full, h.cap, h.near, h.order, h.pins, fun _ ↦ rfl⟩

theorem BinaryBounds.interval (h : BinaryBounds J) {x : Fin J.n → ℤ}
    (hx : J.problem.Feasible x) (j : Fin J.n) : 0 ≤ x j ∧ x j ≤ 1 := by
  obtain ⟨hl, hu⟩ := hx.1.2
  rcases h j with ⟨l, u⟩ | ⟨l, u⟩ | ⟨l, u⟩
  · exact ⟨hl j _ l, hu j _ u⟩
  · exact ⟨hl j _ l, (hu j _ u).trans zero_le_one⟩
  · exact ⟨zero_le_one.trans (hl j _ l), hu j _ u⟩

theorem BinaryBounds.difference (h : BinaryBounds J) {x y : Fin J.n → ℤ}
    (hx : J.problem.Feasible x) (hy : J.problem.Feasible y) :
    (∑ j, |(y - x) j|) < ((J.n + 1 : ℕ) : ℤ) := by
  calc
    _ ≤ ∑ _j : Fin J.n, (1 : ℤ) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have := h.interval hx j
      have := h.interval hy j
      rw [Pi.sub_apply, abs_le]
      omega
    _ < _ := by simp

theorem evaluate_integral (w : Fractions n) (hw : ∀ j, w.den j = 1) (x : Fin n → ℤ) :
    evaluate w.val x = ((w.num ⬝ᵥ x : ℤ) : ℚ) := by
  simp [evaluate, Fractions.val, hw, zsmul_eq_mul, dotProduct, mul_comm]

/-- This compares every pair of feasible points, so it also preserves ties. -/
theorem compare_compress (h : Eligible D g a J) {x y : Fin J.n → ℤ}
    (hx : J.problem.Feasible x) (hy : J.problem.Feasible y) :
    evaluate (compress J).problem.c x ≤ evaluate (compress J).problem.c y ↔
      evaluate J.problem.c x ≤ evaluate J.problem.c y := by
  have he := (weights_spec J.c.num).2 (y - x) (h.pins.difference hx hy)
  rw [dotProduct_sub, dotProduct_sub, sub_nonneg, sub_nonneg] at he
  have hc := evaluate_integral (compress J).c h.compress.integral
  change evaluate (compress J).c.val x ≤ evaluate (compress J).c.val y ↔
    evaluate J.c.val x ≤ evaluate J.c.val y
  rw [hc, hc, evaluate_integral J.c h.integral, evaluate_integral J.c h.integral,
    Int.cast_le, Int.cast_le]
  exact he

theorem BinaryBounds.not_unbounded (h : BinaryBounds J) (x d : Fin J.n → ℤ) :
    ¬ J.problem.Correct (.unbounded x d) := by
  rintro ⟨_, ⟨⟨_, hl, hu⟩, _⟩, hd⟩
  have hz : d = 0 := by
    funext j
    rcases h j with ⟨l, u⟩ | ⟨l, u⟩ | ⟨l, u⟩ <;> exact le_antisymm (hu j _ u) (hl j _ l)
  rw [hz] at hd
  simp [evaluate] at hd

/-- The answer is reused verbatim, including when no word is feasible. -/
theorem correct_compress (h : Eligible D g a J) (z : Answer J.n) :
    (compress J).problem.Correct z ↔ J.problem.Correct z := by
  cases z with
  | infeasible => exact Iff.rfl
  | optimal x =>
    exact ⟨fun ⟨hx, hm⟩ ↦ ⟨hx, fun y hy ↦ (compare_compress h hx hy).mp (hm y hy)⟩,
      fun ⟨hx, hm⟩ ↦ ⟨hx, fun y hy ↦ (compare_compress h hx hy).mpr (hm y hy)⟩⟩
  | unbounded x d =>
    exact iff_of_false (h.compress.pins.not_unbounded x d) (h.pins.not_unbounded x d)

end GroupOptimization.DeltaModularIP.Shared.Pricing

end

/-! # Charging the compression of the replicated weights

The integer machine computes the cutoff from an array length. Its cost
comparison routine reads the original prices in registers, so their
magnitudes enter the intermediate width bound only.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Pricing

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates RationalTape IP
open TrimodularIP.Program TrimodularIP.PriceReduction

variable {Ω : Type*} {J : Ω → Center.Data} {E : Env Ω} {N : Ω → ℕ}

theorem width_input (K : Center.Data) :
    K.input.width = max (nonobjective K).width (Value.fractions K.c).width := by
  simp only [Center.Data.input, nonobjective, Value.width, max_assoc]

/-- Includes both arrays, with one register per denominator. -/
theorem width_compressed_cost (K : Center.Data) :
    (Value.fractions (compress K).c).width ≤
      OAI.Optimization.LinearProgramming.Lattice.radixWidth K.n (K.n + 1) * K.n + 3 := by
  refine max_le (Value.rats_width fun j ↦ ?_) (Value.rats_width fun j ↦ ?_)
  · have h := (weights_spec K.c.num).1 j
    simp only [ratSize, Rat.num_intCast, Rat.den_intCast, show Nat.size 1 = 1 by decide]
    omega
  · change ratSize (1 : ℚ) ≤ _
    rw [show ratSize (1 : ℚ) = 3 by decide]
    exact Nat.le_add_left ..

/-- The degree is uniform over dimensions, groups and objective coefficients. -/
theorem compressedCostBound : ∃ k : ℕ, ∀ K : Center.Data,
    (Value.fractions (compress K).c).width ≤ (K.n + 2)^k := by
  have hn : Time (fun n : ℕ ↦ n) (fun n ↦ n) := Small.base
  obtain ⟨k, hk⟩ := Time.bound ((radixTime hn (hn.add (.const 1))).add (.const 3))
  exact ⟨k, fun K ↦ (width_compressed_cost K).trans (hk K.n)⟩

theorem compressedCostTime (hn : Time N (fun i ↦ (J i).n)) :
    Time N (fun i ↦ (Value.fractions (compress (J i)).c).width) := by
  obtain ⟨k, hk⟩ := compressedCostBound
  exact ((hn.add (.const 2)).pow k).mono fun i ↦ hk (J i)

/-- The full binary-time budget of the new instance fits the old budget
with the width of the original costs removed. -/
theorem compressTime (h : Time N (fun i ↦ (J i).size + (nonobjective (J i)).width)) :
    Time N (fun i ↦ (compress (J i)).size + (compress (J i)).input.width) := by
  have hn : Time N (fun i ↦ (J i).n) :=
    h.mono fun i ↦ by unfold Center.Data.size; omega
  refine (h.add (compressedCostTime hn)).mono fun i ↦ ?_
  rw [width_input]
  change (J i).size + max (nonobjective (J i)).width _ ≤ _
  omega

/-- No seed is supplied as input. On the nonempty branch obtain it from
the first positive denominator. On the empty branch reuse both arrays. -/
theorem weightsRuns :
    ∃ (q : ICode) (d e : ℕ), ∀ {n : ℕ} (w : Fractions n), Runs q d e n (.fractions w)
      (fun out ↦ out = .fractions ⟨weights w.num, fun _ ↦ 1, fun _ ↦ Nat.one_pos⟩) := by
  let X := Σ n, Fractions n
  let size := fun i : X ↦ i.1
  let src := fun i : X ↦ Value.fractions i.2
  let dst := fun i : X ↦ Value.fractions ⟨weights i.2.num, fun _ ↦ 1, fun _ ↦ Nat.one_pos⟩
  have hn : Time size size := Small.base
  have r := (hn.add hn).add (.const 1)
  have words : Time size (fun i ↦ (src i).words) := by
    simp only [src, Value.fractions, Value.words, Value.integerVector, Value.rats_words]
    exact (r.add r).add (.const 1)
  let F := make size src words
  have arg : Act F src := Act.arg _ rfl
  suffices a : Act F dst by
    obtain ⟨q, d, e, run⟩ := Act.finish (N := size) (src := src) (h := words)
      (accept := fun i out ↦ out = dst i) a (fun _ ↦ rfl)
    exact ⟨q, d, e, fun {n} w ↦ run ⟨n, w⟩⟩
  refine arg.fst.len.byZero ?_ ?_
  · refine actCongr (actOn arg (fun i ↦ i.1 = 0)) fun i ↦ ?_
    have hd : i.val.2.den = fun _ ↦ 1 := by
      funext j
      have := j.isLt
      have := i.property
      omega
    simp only [src, dst, Value.fractions, weights, i.property, ite_true, hd]
  have a := actOn arg (fun i ↦ i.1 ≠ 0)
  have hp (i : {i : X // i.1 ≠ 0}) : 0 < i.val.1 := Nat.pos_of_ne_zero i.property
  refine mapAct (seedOfFractions a hp) a.fst fun D hw ↦ ?_
  have u := roundCode hw (hw.len.add (.one D)) hp (fun _ ↦ Nat.succ_pos _)
  refine Run.both (Q := fun _ _ ↦ True) (u.congr fun i ↦ ?_) ?_
  · simp only [weights, ite_eq_right i.property]
  · exact hw.len.vec fun H _ _ ↦ (Run.oneQ H).congr fun _ ↦ by simp

theorem compressedCostAct (arg : Act E (fun i ↦ .fractions (J i).c)) :
    Act E (fun i ↦ .fractions (compress (J i)).c) := by
  obtain ⟨q, d, e, run⟩ := weightsRuns
  obtain ⟨_, h, ok⟩ := subroutine arg (indexBound arg.fst.len) fun i ↦ run (J i).c
  exact actCongr h ok

/-- Assemble the whole query, paying for each copied component. -/
theorem compressAct (arg : Act E (fun i ↦ (J i).input)) :
    Act E (fun i ↦ (compress (J i)).input) :=
  arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.fst.pair (arg.snd.snd.snd.fst.pair
    (arg.snd.snd.snd.snd.fst.pair (compressedCostAct (J := J) arg.snd.snd.snd.snd.snd)))))

end GroupOptimization.DeltaModularIP.Shared.Pricing

/-! # Calling the binary solver with unbounded integral prices

This is the last step of the reduction to a short question. One may build
the replicated instance with its exact prices, compress that objective,
then pass through the solver's answer unchanged.
-/


/-! # A rank-order promise without computing the content

For independent rows of cap one every nonzero maximal minor has the
same magnitude. Multiplying both sides by three avoids all excluded
parameters of Paper II even for content two.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Pricing

open Matrix Polyhedra IP GroupConstrainedIP

variable {p n : ℕ} {A : Mat ℤ p n}

theorem uniform_magnitude (h : LinearIndependent ℚ (overQ A).row)
    (hc : Cap.AtMost (Cap.rowSpace A) 1) (I : Fin p → Fin p) (J : Fin p → Fin n)
    (hd : (A.submatrix I J).det ≠ 0) :
    |(A.submatrix I J).det| = (Cap.content A : ℤ) := by
  have hi : Function.Injective I := by
    by_contra hI
    obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hI
    exact hd (det_zero_of_row_eq hne (by ext k; simp [hij]))
  let σ := Equiv.ofBijective I (Finite.injective_iff_bijective.mp hi)
  have he : (A.submatrix I J).det =
      (Equiv.Perm.sign σ : ℤ) * (A.submatrix id J).det :=
    det_permute σ (A.submatrix id J)
  have hp : Cap.Presents A (Cap.rowSpace A) := ⟨h,rfl⟩
  have hn := (Cap.normalized_ne_zero_iff A J).mpr
    (Int.natAbs_ne_zero.mpr (right_ne_zero_of_mul (he ▸ hd)))
  have ho := hp.atMost_iff.mp hc J
  rw [← Int.natCast_natAbs,he,Int.natAbs_mul,Int.natAbs_of_isUnit (Units.isUnit _),one_mul]
  change (Cap.magnitude A J : ℤ) = _
  rw [← Cap.content_mul_normalized,show Cap.normalized A J = 1 by omega,mul_one]

theorem uniform_rank (h : LinearIndependent ℚ (overQ A).row) :
    (overQ A).rank = p := by
  rw [rank_eq_finrank_span_row,finrank_span_eq_card h,Fintype.card_fin]

theorem uniform_rank_order (h : LinearIndependent ℚ (overQ A).row)
    (hc : Cap.AtMost (Cap.rowSpace A) 1) :
    RankOrderPromise ((3 : ℤ) • A) := by
  have hs : overQ ((3 : ℤ) • A) = (3 : ℚ) • overQ A := by
    ext i j
    simp [overQ]
  unfold RankOrderPromise
  rw [hs,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num)),
    uniform_rank h]
  by_cases hz : p = 0
  · subst p
    exact ⟨0,by norm_num [PermittedParameter],fun I J ↦ .inr (.inl (by simp [det_fin_zero]))⟩
  let a : ℤ := 3^p * (Cap.content A : ℤ)
  have ha : 3 ≤ a := by
    have hp : Cap.Presents A (Cap.rowSpace A) := ⟨h,rfl⟩
    have ht : (3 : ℤ) ≤ 3^p := by
      simpa using pow_le_pow_right₀ (show (1 : ℤ) ≤ 3 by norm_num) (Nat.pos_of_ne_zero hz)
    exact ht.trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hp.content_pos))
  refine ⟨a,by simp [PermittedParameter]; omega,fun I J ↦ ?_⟩
  change InMinorSet a ((3 : ℤ) • A.submatrix I J).det
  rw [det_smul,Fintype.card_fin]
  by_cases hd : (A.submatrix I J).det = 0
  · exact .inl (by rw [hd,mul_zero])
  refine .inr (.inr (.inl ?_))
  rw [abs_mul,uniform_magnitude h hc I J hd,abs_of_nonneg (by positivity : (0 : ℤ) ≤ 3^p),
    abs_of_nonneg (by omega : 0 ≤ a)]

/-- Neither the group nor the box or the objective is altered. -/
def tripleEquations (J : Center.Data) : Center.Data :=
  ⟨J.p,J.n,J.L,⟨(3 : ℤ) • J.sys.T,(3 : ℤ) • J.sys.b,J.sys.lower,J.sys.upper⟩,J.c⟩

theorem tripleEquations_correct (J : Center.Data) (z : Answer J.n) :
    (tripleEquations J).problem.Correct z ↔ J.problem.Correct z := by
  have cancel (x y : Vec ℤ J.p) : (3 : ℤ) • x = (3 : ℤ) • y ↔ x = y := by
    simp only [funext_iff,Pi.smul_apply,smul_eq_mul,mul_right_inj' (by norm_num : (3 : ℤ) ≠ 0)]
  have ray (x : Vec ℤ J.p) : (3 : ℤ) • x = 0 ↔ x = 0 := by
    simpa only [smul_zero] using cancel x 0
  have scale (x : Vec ℤ J.n) :
      ((3 : ℤ) • J.sys.T) *ᵥ x = (3 : ℤ) • (J.sys.T *ᵥ x) := by
    rw [Matrix.smul_mulVec]
  have hf : (tripleEquations J).problem.Feasible = J.problem.Feasible := by
    funext x
    apply propext
    exact and_congr (and_congr ((congrArg (· = (3 : ℤ) • J.sys.b) (scale x)).to_iff.trans
      (cancel _ _)) Iff.rfl) Iff.rfl
  have hr : (tripleEquations J).problem.Recession = J.problem.Recession := by
    funext x
    apply propext
    exact and_congr ((congrArg (· = 0) (scale x)).to_iff.trans (ray _)) Iff.rfl
  rw [IP.Instance.Correct,hf,hr]
  rfl

end GroupOptimization.DeltaModularIP.Shared.Pricing

end

/-! # Charging for the multiplication of both sides of the equations -/

namespace GroupOptimization.DeltaModularIP.Shared.Pricing

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program

variable {Ω : Type*} {E : Env Ω} {J : Ω → Center.Data}

theorem tripleEquations_code (arg : SP E (fun i ↦ (J i).input)) :
    SP E (fun i ↦ (tripleEquations (J i)).input) := by
  have u := Run.oneQ E
  have three : SP E (fun _ ↦ .rat (↑(3 : ℤ))) :=
    ((u.addQ u).addQ u).congr fun _ ↦ by norm_num
  have mat : SP E (fun i ↦ .integerMatrix ((3 : ℤ) • (J i).sys.T)) := by
    refine arg.snd.fst.len.vec fun _ l hi ↦ ?_
    exact (three.pull l).timesHeights ((arg.snd.fst.pull l).get (i := fun k ↦ k.2) hi)
  exact arg.fst.both (mat.both ((three.timesHeights arg.snd.snd.fst).both arg.snd.snd.snd))

/-- Full row rank forces both equation arrays to be empty when there are
no columns. Otherwise a cost denominator provides the numerical unit. -/
theorem tripleEquations_act (arg : Act E (fun i ↦ (J i).input))
    (h : ∀ i, LinearIndependent ℚ (overQ (J i).sys.T).row) :
    Act E (fun i ↦ (tripleEquations (J i)).input) := by
  refine arg.snd.snd.snd.snd.snd.fst.len.byZero ?_ ?_
  · refine actCongr (actOn arg fun i ↦ (J i).n = 0) fun i ↦ ?_
    have hp := rank_le_card_width (overQ (J i.val).sys.T)
    rw [uniform_rank (h i.val),Fintype.card_fin,i.property] at hp
    have he (k : Fin (J i.val).p) : False := by have := k.isLt; omega
    have hm : (3 : ℤ) • (J i.val).sys.T = (J i.val).sys.T := by
      ext k
      exact (he k).elim
    have hb : (3 : ℤ) • (J i.val).sys.b = (J i.val).sys.b :=
      funext fun k ↦ (he k).elim
    simp only [Center.Data.input,tripleEquations,hm,hb]
  have a := actOn arg fun i ↦ (J i).n ≠ 0
  have seed := seedOfFractions a.snd.snd.snd.snd.snd (fun i ↦ Nat.pos_of_ne_zero i.property)
  exact mapAct seed a fun _ hx ↦
    tripleEquations_code (J := fun i : {i // (J i).n ≠ 0} ↦ J i.val) hx

end GroupOptimization.DeltaModularIP.Shared.Pricing

/-! # Strongly polynomial pricing for cap one

The finite bound on the degrees adapts the argument in Paper II,
`GroupConstrainedIP/RegularRows.lean`. The same equation program runs
for all tables. The bound is used only in the analysis.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Pricing

open IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program

private theorem enlarge {q : ICode} {d e s d' e' s' : ℕ} {x : Value} {P : Value → Prop}
    (run : Runs q d e s x P) (hd : d ≤ d') (he : e ≤ e') (hs : s ≤ s') :
    Runs q d' e' s' x P := by
  obtain ⟨t,out,ht,hc,time,bits,ok⟩ := run
  refine ⟨t,out,ht,hc,time.trans (Nat.mul_le_mul_left 1 ?_),
    bits.trans (Nat.mul_le_mul_left 1 ?_),ok⟩
  · exact (Nat.pow_le_pow_left (by omega : s + 2 ≤ s' + 2) d).trans
      (Nat.pow_le_pow_right (by omega) hd)
  exact (Nat.pow_le_pow_left (by omega : s + x.width + 2 ≤ s' + x.width + 2) e).trans
    (Nat.pow_le_pow_right (by omega) he)

/-- Take the maximum over all group laws on sets of size at most `g`.
The numbering in each input transports its law to one of these sets. -/
theorem rankOrderBounded :
    ∃ q : ICode, ∀ g : ℕ, ∃ d e : ℕ, ∀ J : Center.Data, J.L.m ≤ g →
      RankOrderPromise J.sys.T → Solves q d e J.size J.input J.problem.Correct := by
  obtain ⟨q,hq⟩ := equationsWithVariableBounds
  refine ⟨q,fun g ↦ ?_⟩
  let law (m : ℕ) : Finite (AddCommGroup (Fin m)) := Finite.of_injective
    (fun H : AddCommGroup (Fin m) ↦ H.toAdd.add)
    (fun _ _ he ↦ AddCommGroup.ext he)
  let Family := Σ m : Fin (g+1), AddCommGroup (Fin m.val)
  choose d e run using fun M : Family ↦ @hq (Fin M.1.val) M.2 _
  obtain ⟨b,hb⟩ := Finite.exists_le (fun M : Family ↦ d M + e M)
  refine ⟨b,b,fun J hm h ↦ ?_⟩
  let M : Family := ⟨⟨J.L.m,Nat.lt_succ_of_le hm⟩,J.L.e.addCommGroup⟩
  have iso := @AddEquiv.symm _ _ J.L.e.add J.L.add.toAdd J.L.e.addEquiv
  have bd := hb M
  exact enlarge (run M J iso h) (by omega) (by omega) le_rfl

theorem uniformEquations :
    ∀ g : ℕ, ∃ (q : ICode) (d e : ℕ), ∀ J : Center.Data,
      LinearIndependent ℚ (overQ J.sys.T).row →
      Cap.AtMost (Cap.rowSpace J.sys.T) 1 → J.L.m ≤ g →
      Solves q d e J.size J.input J.problem.Correct := by
  intro g
  obtain ⟨q,hq⟩ := rankOrderBounded
  obtain ⟨d,e,run⟩ := hq g
  let Ω := {J : Center.Data // LinearIndependent ℚ (overQ J.sys.T).row ∧
    Cap.AtMost (Cap.rowSpace J.sys.T) 1 ∧ J.L.m ≤ g}
  let J : Ω → Center.Data := Subtype.val
  let N := fun i ↦ (J i).size
  let src := fun i ↦ (J i).input
  have words : Time N (fun i ↦ (src i).words) := centerInputWords.pull J
  let E := make N src words
  have arg : Act E src := Act.arg _ rfl
  have data := tripleEquations_act (J := J) arg (fun i ↦ i.property.1)
  let valid := fun i out ↦ ∃ z, out = Value.ipAnswer z ∧ (J i).problem.Correct z
  have answers : Computes E valid := by
    obtain ⟨out,hout,ok⟩ := subroutine data (s := N) Small.base fun i ↦
      run (tripleEquations (J i)) i.property.2.2
        (uniform_rank_order i.property.1 i.property.2.1)
    refine ⟨out,hout,fun i ↦ ?_⟩
    obtain ⟨z,hz,h⟩ := ok i
    exact ⟨z,hz,(tripleEquations_correct (J i) z).mp h⟩
  obtain ⟨out,hout,ok⟩ := answers
  obtain ⟨p,b,c,h⟩ := Act.finish (N := N) (src := src) (h := words) (accept := valid) hout ok
  exact ⟨p,b,c,fun K hf hc hm ↦ h ⟨K,hf,hc,hm⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Pricing

/-! # A short pricing query and its continuation

The access relation and branching construction come from
`TrimodularIP.SingleCall`. For pricing, the single time bound covers
both the entire equation instance and its register width.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Pricing

open GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine TrimodularIP.Program
open TrimodularIP.SingleCall (Access)

def cost : Option Center.Data → ℕ
  | none => 0
  | some J => J.size + J.input.width

/-- Pick the query before receiving a reply. The continuation can replay
the original computation on any family of inputs with correct replies. -/
def Once (Δ a : ℕ) {Ω : Type} (E : Env Ω) (P : Ω → Value → Prop) : Prop :=
  ∃ q : Ω → Option Center.Data,
    Act E (fun i ↦ message (q i)) ∧
    (∀ i, fits Δ Δ a (cost (q i)) (q i)) ∧
    Time E.N (fun i ↦ cost (q i)) ∧
    ∀ {Ξ : Type} (D : Env Ξ) (π : Ξ → Ω), Access D E π →
      ∀ {v : Ξ → Value}, Act D v → (∀ j, reply (q (π j)) (v j)) →
        Computes D (fun j ↦ P (π j))

variable {Δ a : ℕ} {Ω : Type} {E : Env Ω} {P : Ω → Value → Prop}

theorem Once.pure {n : Ω → ℕ} (hn : Act E (fun i ↦ .idx (n i)))
    (h : Computes E P) : Once Δ a E P := by
  refine ⟨fun _ ↦ none,(hn.bool false).pair (hn.bool false),fun _ ↦ trivial,.const 0,?_⟩
  intro Ξ D π access v _ _
  obtain ⟨y,hy,hP⟩ := h
  exact ⟨_,access.act hy,fun i ↦ hP (π i)⟩

theorem Once.active {J : Ω → Center.Data}
    (arg : Act E (fun i ↦ (J i).input))
    (ok : ∀ i, Eligible Δ Δ a (J i))
    (time : Time E.N (fun i ↦ (J i).size + (J i).input.width))
    (post : ∀ {Ξ : Type} (D : Env Ξ) (π : Ξ → Ω), Access D E π →
      ∀ {v : Ξ → Value}, Act D v → (∀ j, reply (some (J (π j))) (v j)) →
        Computes D (fun j ↦ P (π j))) :
    Once Δ a E P := by
  refine ⟨fun i ↦ some (J i),?_,fun i ↦ ⟨ok i,le_rfl⟩,time,post⟩
  exact (arg.snd.fst.len.bool true).pair arg

/-- Both stages use the same charged test. Its two branches may have
different query size bounds, so take the larger exponent. -/
theorem Once.branch {C : Ω → Prop} [DecidablePred C]
    (h : Act E (fun i ↦ .bit (decide (C i))))
    (yes : Once Δ a (E.on C) (fun i ↦ P i.val))
    (no : Once Δ a (E.on fun i ↦ ¬ C i) (fun i ↦ P i.val)) :
    Once Δ a E P := by
  obtain ⟨y,hy,fy,⟨d,hd⟩,ky⟩ := yes
  obtain ⟨z,hz,fz,⟨e,he⟩,kz⟩ := no
  let q := fun i ↦ if t : C i then y ⟨i,t⟩ else z ⟨i,t⟩
  have qy (i : {i // C i}) : q i.val = y i := by simp [q,i.2]
  have qz (i : {i // ¬ C i}) : q i.val = z i := by simp [q,i.2]
  refine ⟨q,?_,?_,⟨max d e,?_⟩,?_⟩
  · obtain ⟨_,test⟩ := h
    exact Seed.Integral.split (E := E) (C := C) test
      (actCongr hy fun i ↦ congrArg message (qy i).symm)
      (actCongr hz fun i ↦ congrArg message (qz i).symm)
  · intro i
    by_cases t : C i
    · rw [show q i = _ from qy ⟨i,t⟩]
      exact fy _
    rw [show q i = _ from qz ⟨i,t⟩]
    exact fz _
  · intro i B _
    change cost (q i) ≤ _
    by_cases t : C i
    · rw [show q i = _ from qy ⟨i,t⟩]
      exact (hd ⟨i,t⟩ B trivial).trans
        (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    rw [show q i = _ from qz ⟨i,t⟩]
    exact (he ⟨i,t⟩ B trivial).trans
      (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  intro Ξ D π l v hv ok
  refine branchAct (C := fun j ↦ C (π j)) (l.act h) ?_ ?_
  · refine ky _ _ (l.on C) (actOn hv _) (fun j ↦ ?_)
    rw [← qy]
    exact ok j.val
  refine kz _ _ (l.on (fun i ↦ ¬ C i)) (actOn hv _) (fun j ↦ ?_)
  rw [← qz]
  exact ok j.val

end GroupOptimization.DeltaModularIP.Shared.Pricing

end

/-! # Compile a pricing plan into two charged programs

As in `TrimodularIP.SingleCall.Contract`, the second input family contains
every permitted reply to the query selected on the first input family.
The time parameter of both programs is the original dimension sum.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Pricing

open GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine TrimodularIP.Program
open TrimodularIP.SingleCall (Access)

variable {Δ a : ℕ}

/-- Even a reply with two vectors uses at most four words per variable
plus seven words for the vector lengths, pairs and tags. -/
theorem reply_words {q : Option Center.Data} {v : Value} (h : reply q v) :
    v.words ≤ 4 * cost q + 7 := by
  cases q with
  | none =>
    change v = noResult at h
    simp [h,noResult,Value.words,cost]
  | some J =>
    obtain ⟨z,rfl,_⟩ := h
    cases z <;> simp only [Value.ipAnswer,Value.integerVector,Value.rats_words,
      Value.words,cost,Center.Data.size] <;> omega

private theorem fits_of_cost {q : Option Center.Data} {b : ℕ}
    (h : fits Δ Δ a (cost q) q) (hb : cost q ≤ b) : fits Δ Δ a b q := by
  cases q with
  | none => trivial
  | some J => exact ⟨h.1,hb⟩

/-- No data from the first stage is added to the decoder's input. Access
to that computation is justified by projecting the original input out of
the pair and charging for the replay. -/
theorem shortReduction_of_once
    (h : ∀ {Ω : Type} {E : Env Ω} {I : Ω → Instance},
      Act E (fun i ↦ (I i).input) → (∀ i, (I i).Promised Δ) →
      (∀ i, d₂ (I i).kernel ≤ a) →
      Once Δ a E (fun i out ↦ ∃ z, out = .ipAnswer z ∧ (I i).Correct z)) :
    ShortReductionAt Δ a := by
  let Ω := {I : Instance // I.Promised Δ ∧ d₂ I.kernel ≤ a}
  let N := fun i : Ω ↦ i.val.m + i.val.n
  let src := fun i : Ω ↦ i.val.input
  have sw : Time N (fun i ↦ (src i).words) := Program.inputWords.pull (fun i : Ω ↦ i.val)
  let E := make N src sw
  have arg : Act E src := Act.arg _ rfl
  obtain ⟨q,hq,hf,ht,next⟩ :=
    h (I := fun i : Ω ↦ i.val) arg (fun i ↦ i.2.1) (fun i ↦ i.2.2)
  obtain ⟨k,hk⟩ := ht.bound
  obtain ⟨pre,d,e,before⟩ := Act.finish (N := N) (src := src) (h := sw)
    (accept := fun i v ↦ v = message (q i)) hq (fun _ ↦ rfl)
  let Ξ := {j : Ω × Value // reply (q j.1) j.2}
  let π := fun j : Ξ ↦ j.val.1
  let v := fun j : Ξ ↦ j.val.2
  let data := fun j : Ξ ↦ Value.pair (src (π j)) (v j)
  have vw : Time (N ∘ π) (fun j ↦ (v j).words) :=
    ((((Small.const 4).mul ht).add (.const 7)).pull π).mono fun j ↦ reply_words j.2
  have words : Time (N ∘ π) (fun j ↦ (data j).words) :=
    ((sw.pull π).add vw).add (.const 1)
  let D := make (N ∘ π) data words
  have pair : Act D (fun j ↦ .pair (src (π j)) (v j)) := Act.arg _ rfl
  have access : Access D E π :=
    ⟨rfl,fun j _ hb ↦ (le_max_left _ (v j).width).trans hb,pair.fst⟩
  obtain ⟨z,hz,ok⟩ := next D π access pair.snd (fun j ↦ j.2)
  obtain ⟨post,d',e',after⟩ := Act.finish (N := N ∘ π) (src := data) (h := words)
    (accept := fun j out ↦ ∃ z, out = .ipAnswer z ∧ (π j).val.Correct z) hz ok
  refine ⟨pre,post,d,e,d',e',k,fun I hp ha ↦ ?_⟩
  let i : Ω := ⟨I,hp,ha⟩
  exact ⟨q i,fits_of_cost (hf i) (hk i),before i,fun y hy ↦ after ⟨(i,y),hy⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Pricing

end

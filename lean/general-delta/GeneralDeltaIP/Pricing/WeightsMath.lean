import GeneralDeltaChallenges.Weights
import TrimodularIP.Compression.Dialogue

/-! # Order preservation on the entire binary box

Apply the trimodular Frank–Tardos program to the integral numerators with
cutoff one greater than the number of binary variables. This allows the
original prices of 8eb034986983d9e2(3) to be replicated first. No price
bound for the earlier lattice or interval calculations is needed here.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Pricing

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

theorem feasible_compress (J : Center.Data) (x : Fin J.n → ℤ) :
    (compress J).problem.Feasible x ↔ J.problem.Feasible x := Iff.rfl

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

end GroupOptimization.GeneralDeltaIP.Pricing

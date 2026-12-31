import GeneralDeltaChallenges.Penalty
import Mathlib.Tactic.Linarith

/-! # Cost of leaving a pinned interval -/

namespace GroupOptimization.GeneralDeltaIP.Gain

variable {N : ℕ} (I : Box N) (c x : Fin N → ℤ)

theorem norm_nonneg : 0 ≤ norm c :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem violation_nonneg : 0 ≤ violation I x :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (le_max_right ..) (le_max_right ..)

theorem violation_eq_zero : violation I x = 0 ↔ I.Contains x := by
  unfold violation
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ add_nonneg (le_max_right ..) (le_max_right ..))]
  simp only [Finset.mem_univ, forall_true_left, Box.Contains]
  exact forall_congr' fun _ ↦ by omega

/-- Uniform lower bound, with an extra margin for each unit of violation. -/
theorem lower_bound : -norm c + (1 + 2 * norm c) * violation I x ≤ price I c x := by
  let d (i : Fin N) := max (I.lower i - x i) 0 + max (x i - I.upper i) 0
  have coord (i : Fin N) : -|c i| - norm c * d i ≤ c i * x i := by
    have hci : |c i| ≤ norm c :=
      Finset.single_le_sum (f := fun j ↦ |c j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have hxi : |x i| ≤ 1 + d i := by
      have := I.bounds i
      unfold d
      rw [abs_le]
      omega
    have hd : 0 ≤ d i := add_nonneg (le_max_right ..) (le_max_right ..)
    have hl := mul_le_mul_of_nonneg_left hxi (abs_nonneg (c i))
    have hr := mul_le_mul_of_nonneg_right hci hd
    have hn := neg_abs_le (c i * x i)
    rw [abs_mul] at hn
    linarith
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ coord i)
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at h
  change -norm c - norm c * violation I x ≤ c ⬝ᵥ x at h
  unfold price
  linarith

theorem price_in (h : I.Contains x) : price I c x = c ⬝ᵥ x ∧ price I c x ≤ norm c := by
  have he : price I c x = c ⬝ᵥ x := by
    rw [price, (violation_eq_zero I x).mpr h, mul_zero, add_zero]
  refine ⟨he,he.trans_le (Finset.sum_le_sum fun i _ ↦ ?_)⟩
  have hi := h i
  have hb := I.bounds i
  rcases show x i = 0 ∨ x i = 1 by omega with hz | hz
  · rw [hz,mul_zero]
    exact abs_nonneg _
  · rw [hz,mul_one]
    exact le_abs_self _

theorem price_out (h : ¬ I.Contains x) : norm c < price I c x := by
  have hn := mt (violation_eq_zero I x).mp h
  have hm := norm_nonneg c
  have hv := violation_nonneg I x
  have hh := mul_le_mul_of_nonneg_left (show 1 ≤ violation I x by omega)
    (show 0 ≤ 1 + 2 * norm c by omega)
  exact lt_of_lt_of_le (by linarith) (lower_bound I c x)

theorem price_bdd : -norm c ≤ price I c x := by
  have hm := norm_nonneg c
  exact (le_add_of_nonneg_right (mul_nonneg (by omega) (violation_nonneg I x))).trans
    (lower_bound I c x)

end GroupOptimization.GeneralDeltaIP.Gain

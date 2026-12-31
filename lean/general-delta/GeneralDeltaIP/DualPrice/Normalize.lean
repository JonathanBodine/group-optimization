import GeneralDeltaChallenges.DualPrice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field

/-! # Normalizing the separating combination

A nonnegative combination with vanishing centered gains and strictly
negative centered cost has positive total weight. Dividing by the total
produces a mixture at the target that violates the threshold.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain.DualPrice

variable {ι : Type} [Fintype ι] {r : ℕ} {v : ι → Fin r → ℤ} {c : ι → ℤ}
  {t : Fin r → ℤ} {V : ℤ}

theorem normalize {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i)
    (hg : ∀ j, ∑ i, y i * ((v i j : ℝ) - t j) = 0)
    (hc : ∑ i, y i * ((c i : ℝ) - V) < 0) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∀ j, ∑ i, w i * (v i j : ℝ) = (t j : ℝ)) ∧ ∑ i, w i * (c i : ℝ) < V := by
  have hsum : 0 < ∑ i, y i := by
    have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hy i)
    apply lt_of_le_of_ne hn
    intro he
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hy i)).mp he.symm
    have h0 (i) := hz i (Finset.mem_univ _)
    simp [h0] at hc
  refine ⟨fun i => y i / ∑ j, y j, fun i => div_nonneg (hy i) hsum.le,
    by rw [← Finset.sum_div, div_self hsum.ne'], ?_, ?_⟩
  · intro j
    have h := hg j
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_eq_zero] at h
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [div_eq_iff hsum.ne', h, mul_comm]
  · simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_neg] at hc
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [div_lt_iff₀ hsum, mul_comm (V : ℝ)]
    exact hc

end GroupOptimization.GeneralDeltaIP.Gain.DualPrice

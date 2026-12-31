import GeneralDeltaChallenges.Residual
import GeneralDeltaIP.AbsoluteBasic.Results
import GeneralDeltaIP.BasicLift.Results

/-! # Bounded denominators for an absolute-value objective

At a basic point the factorial-scaled vector is integral. Retaining
the orthant is useful when all the original coordinates are nonnegative.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix

theorem absolute_preimage {N d : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {A : Matrix J (Fin N) ℤ} (minor : MaxMinors A d) (x c : Fin N → ℝ) (b : J → ℤ)
    (hc : ∀ i, 0 ≤ c i) (hx : realMatrix A *ᵥ x = fun j ↦ (b j : ℝ)) :
    ∃ y : Fin N → ℝ, realMatrix A *ᵥ y = (fun j ↦ (b j : ℝ)) ∧
      (∀ i, (0 ≤ x i → 0 ≤ y i) ∧ (x i ≤ 0 → y i ≤ 0)) ∧
      (∑ i, c i * |y i|) ≤ (∑ i, c i * |x i|) ∧
      ∀ i, ∃ t : ℤ, (d.factorial : ℝ) * y i = t := by
  obtain ⟨y,he,sign,price,ind⟩ := abs_basic A x c hc
  have eq := he.trans hx
  let F := univ.filter (fun i ↦ y i ≠ 0)
  refine ⟨y,eq,sign,price,lift_independent minor F y b ?_ eq ?_⟩
  · intro i hi
    by_contra h
    exact hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact fun w hw ↦ ind w (fun i hi ↦ hw i (by simp [F,hi]))

theorem support_card {N K : ℕ} (z : Fin N → ℤ)
    (small : (∑ i, |(z i : ℝ)|) ≤ (K : ℝ)) : (univ.filter (fun i ↦ z i ≠ 0)).card ≤ K := by
  let S := univ.filter (fun i ↦ z i ≠ 0)
  have bound : (S.card : ℝ) ≤ K := by
    calc
      _ = ∑ _ ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ S, |(z i : ℝ)| := by
        refine sum_le_sum fun i hi ↦ ?_
        have hn := (mem_filter.mp hi).2
        have h : 1 ≤ |z i| := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast (Int.natAbs_pos.mpr hn)
        exact_mod_cast h
      _ ≤ ∑ i, |(z i : ℝ)| := sum_le_sum_of_subset_of_nonneg (subset_univ S) (by intros; positivity)
      _ ≤ _ := small
  exact_mod_cast bound

end GroupOptimization.GeneralDeltaIP.Gain

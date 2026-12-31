import GeneralDeltaIP.ClauseBonus.Count

/-! # Recovering complete assignments from the bonus objective -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Clause

open Finset
open scoped Classical

theorem bonus : Bonus := by
  intro V H _ _ C w l S ind
  have single := exclusive ind
  refine ⟨label_sum _ _, single.recover, ?_⟩
  intro b le
  rw [reward_sum w (exclusive_select b), read_select, covered_all.mpr (complete_select b),
    reward_sum w single] at le
  have full : Complete S := by
    by_contra miss
    have strict : (covered S).card < (univ : Finset (V × Literal V)).card :=
      card_lt_card ⟨subset_univ _, fun sub ↦
        miss (covered_all.mp (Subset.antisymm (subset_univ _) sub))⟩
    have count : ((covered S).card : ℤ) + 1 ≤ ((univ : Finset (V × Literal V)).card : ℤ) :=
      by omega
    have nn : 0 ≤ budget w := sum_nonneg fun _ _ ↦ abs_nonneg _
    have step := mul_le_mul_of_nonneg_right count (show 0 ≤ extra w by unfold extra; omega)
    rw [add_mul, one_mul] at step
    have bd := value_diff w (read S) b
    unfold extra at step le
    omega
  rw [covered_all.mpr full] at le
  exact ⟨full, by omega⟩

end GroupOptimization.GeneralDeltaIP.Stable.Clause

import GeneralDeltaChallenges.KeepGain

/-! # Total error under a bounded linear functional

Choose each sign to make its contribution nonnegative. Overlap bounds
the absolute value of the signed sum in every coordinate. Adding one
to that bound gives a positive scale even when the overlap vanishes.
-/

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Matrix Finset Gain

theorem smallError : SmallError := by
  intro N h t b T F A H nonneg overlap e data f bound
  let s := fun i ↦ if 0 ≤ f (e i) then (1 : ℝ) else -1
  let w := ∑ i, s i • e i
  have value : f w = ∑ i, |f (e i)| := by
    unfold w
    rw [map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : 0 ≤ f (e i)
    · simp [s,hi,abs_of_nonneg hi]
    simp [s,hi,abs_of_neg (lt_of_not_ge hi)]
  have supp : On F w := by
    intro j hj
    unfold w
    rw [Finset.sum_apply]
    exact sum_eq_zero fun i _ ↦ by simp [(data i).1 j hj]
  have ker : realMatrix T *ᵥ w = 0 := by
    unfold w
    rw [mulVec_sum]
    exact sum_eq_zero fun i _ ↦ by rw [mulVec_smul,(data i).2.2.1,smul_zero]
  have size (j) : |w j| ≤ (b : ℝ) * H := by
    unfold w
    rw [Finset.sum_apply]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ i, if j ∈ A i then H else 0) ?_ ?_)
    · refine sum_le_sum fun i _ ↦ ?_
      by_cases hi : j ∈ A i
      · have unit : |s i| = 1 := by unfold s; split <;> simp
        rw [ite_eq_left hi,Pi.smul_apply,smul_eq_mul,abs_mul,unit,one_mul]
        exact (data i).2.2.2 j
      simp [hi,(data i).2.1 j hi]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast overlap j) nonneg
  let c := 1 + (b : ℝ) * H
  have pos : 0 < c := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Nat.cast_nonneg _) nonneg)
  have test := bound (c⁻¹ • w) (fun i hi ↦ by simp [supp i hi])
    (by rw [mulVec_smul,ker,smul_zero]) (fun i ↦ by
      rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos,mul_one]
      exact (size i).trans (le_add_of_nonneg_left zero_le_one))
  rwa [map_smul,smul_eq_mul,value,inv_mul_le_iff₀ pos,mul_one] at test

end GroupOptimization.GeneralDeltaIP.Terrain

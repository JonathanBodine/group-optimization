import GeneralDeltaChallenges.ExtendRows
import GeneralDeltaIP.Cap.Bounds
import GeneralDeltaIP.RestrictionMinor.Results

/-! # Extending a row restriction to a full minor

On the transpose, the pivot extension in `restriction_minor` completes the
chosen rows to a nonsingular full minor. The integral factorization makes
the chosen determinant divide that full determinant.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Matrix

theorem extendRows : ExtendRows := by
  intro D k I h f s V eq
  by_cases hz : (I.A.submatrix f s).det = 0
  · simp [hz]
  have hs : Function.Injective s := by
    intro i j he
    by_contra ne
    exact hz (det_zero_of_column_eq ne (by simp [he]))
  have full : MaxMinors I.Aᵀ D := by
    obtain ⟨rows,hr⟩ := (Cap.presents_transpose I.A h.1).exists_ne_zero
    refine ⟨⟨rows, Int.natAbs_ne_zero.mp hr⟩, fun g ↦ ?_⟩
    rw [← transpose_submatrix,det_transpose]
    exact h.2 g
  have factor : I.Aᵀ.submatrix id f = Vᵀ * I.Aᵀ.submatrix s f := by
    rw [← transpose_submatrix,← transpose_submatrix,eq,transpose_mul]
  have bound := restriction_minor I.Aᵀ full ⟨s,hs⟩ f Vᵀ factor
  rw [← transpose_submatrix,det_transpose] at bound
  exact bound

end GroupOptimization.GeneralDeltaIP.Gain.Reading

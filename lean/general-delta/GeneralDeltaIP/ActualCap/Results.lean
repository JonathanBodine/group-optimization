import GeneralDeltaChallenges.ActualGround
import GeneralDeltaIP.ActualSquare.Results
import GeneralDeltaIP.SignedReduction.Results
import GeneralDeltaIP.Trace.Basic
import GeneralDeltaIP.Cap.Bounds

/-! # Bounding the cap by the largest binary rank loss on a set of rows -/

namespace GroupOptimization.GeneralDeltaIP.Actual

open Matrix Module Gain.Reading

private theorem selected_rank {N m : ℕ} (K : Type) [Field K]
    (A : Matrix (Fin N) (Fin m) ℤ) (I : Fin m → Fin N) :
    finrank K (Binary.project (readings K A) (Set.range I)) =
      ((A.submatrix I id).map (Int.castRingHom K)).rank := by
  rw [Trace.finrank_project_range,Replication.copies,readings,Submodule.map_span,
    ← Set.range_comp,rank_eq_finrank_span_cols]
  rfl

theorem signedCap : SignedCap := by
  intro N m k A simple root defect
  have eq : readings ℚ A = Cap.rowSpace Aᵀ := by
    rw [Cap.rowSpace,transpose_map,row_transpose,readings]
  rw [eq,Cap.rho_le_iff]
  apply Cap.atMost_transpose A (readingRank (inverse A simple root).1 ℚ)
  intro I
  by_cases zero : (A.submatrix I id).det = 0
  · simp [zero]
  have nz : ((A.submatrix I id).map (Int.castRingHom ℚ)).det ≠ 0 := by
    have nz' := (Int.cast_ne_zero (α := ℚ)).mpr zero
    rw [Int.cast_det] at nz'
    exact nz'
  have loss := defect (Set.range I)
  rw [selected_rank,selected_rank,rank_eq_finrank_span_cols,
    finrank_span_eq_card (linearIndependent_cols_of_det_ne_zero nz),Fintype.card_fin] at loss
  refine (squareBound (A.submatrix I id) (fun i ↦ simple (I i))).trans ?_
  exact Nat.pow_le_pow_right (by decide) (by omega)

end GroupOptimization.GeneralDeltaIP.Actual

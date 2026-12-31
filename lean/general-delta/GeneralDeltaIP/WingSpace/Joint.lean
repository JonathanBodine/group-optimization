import GeneralDeltaChallenges.Mixed
import GeneralDeltaIP.Replication.Read

/-! # Column operations on a joint equation space

The two sets of equations need not be independent. Both signing
and copying act by a common linear map on the rational rows.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Matrix Cap Gain

variable {N n h k r : ℕ} {T : Matrix (Fin k) (Fin N) ℤ}
  {M : Matrix (Fin h) (Fin N) ℤ} {P : Matrix (Fin r) (Fin N) ℤ}

theorem read_joint (eq : rowSpace T = rowSpace M ⊔ rowSpace P) (π : Fin n → Fin N) :
    rowSpace (T.submatrix id π) = rowSpace (M.submatrix id π) ⊔ rowSpace (P.submatrix id π) := by
  have read {l : ℕ} (U : Matrix (Fin l) (Fin N) ℤ) :
      rowSpace (U.submatrix id π) = Replication.copies (rowSpace U) π :=
    Replication.span_read _ _
  rw [read, read, read, eq]
  exact Submodule.map_sup _ _ _

theorem sign_joint (eq : rowSpace T = rowSpace M ⊔ rowSpace P) (σ : Fin N → ℤ) :
    rowSpace (signedCols T σ) = rowSpace (signedCols M σ) ⊔ rowSpace (signedCols P σ) := by
  let f : (Fin N → ℚ) →ₗ[ℚ] (Fin N → ℚ) :=
    { toFun := fun x i ↦ x i * σ i
      map_add' := by intros; ext; simp [add_mul]
      map_smul' := by intros; ext; simp [mul_assoc] }
  have sign {l : ℕ} (U : Matrix (Fin l) (Fin N) ℤ) :
      rowSpace (signedCols U σ) = (rowSpace U).map f := by
    rw [rowSpace, rowSpace, Submodule.map_span, ← Set.range_comp]
    refine congrArg (Submodule.span ℚ) (congrArg Set.range ?_)
    funext i j
    exact Int.cast_mul _ _
  rw [sign, sign, sign, eq, Submodule.map_sup]

end GroupOptimization.GeneralDeltaIP.Flow

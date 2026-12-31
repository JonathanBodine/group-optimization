import GeneralDeltaChallenges.GainRows
import GeneralDeltaIP.PivotExtension.Results

/-! # Retaining the old rows on a scaled pivot

Replacing the first rows by the prescribed equations gives a block upper
triangular pivot. Its nonzero determinant also certifies the row dimension.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Module Submodule GroupConstrainedIP.MinorBounds

variable {N h r : ℕ}

theorem gain_det (T : Matrix (Fin h) (Fin N) ℤ)
    (P : Matrix (Fin h ⊕ Fin r) (Fin N) ℤ) (I : Fin h → Fin N) (J : Fin r → Fin N)
    (d : ℤ) (hp : P.submatrix id (Sum.elim I J) = d • 1) :
    ((fromRows T (P.submatrix Sum.inr id)).submatrix id (Sum.elim I J)).det =
      (T.submatrix id I).det * d ^ r := by
  have he : (fromRows T (P.submatrix Sum.inr id)).submatrix id (Sum.elim I J) =
      fromBlocks (T.submatrix id I) (T.submatrix id J) 0 (d • 1) := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · have hij := congrFun (congrFun hp (Sum.inr i)) (Sum.inl j)
      simpa [Matrix.one_apply] using hij
    · have hij := congrFun (congrFun hp (Sum.inr i)) (Sum.inr j)
      change P (Sum.inr i) (J j) = (d • (1 : Matrix (Fin r) (Fin r) ℤ)) i j
      rw [Matrix.smul_apply]
      simpa [Matrix.one_apply] using hij
  rw [he, det_fromBlocks_zero₂₁, det_smul, det_one, mul_one, Fintype.card_fin]

theorem span_of_pivot {J : Type} [Fintype J] [DecidableEq J]
    (A : Matrix J (Fin N) ℤ) (U : Submodule ℚ (Fin N → ℚ)) (I : J → Fin N)
    (hd : Fintype.card J = finrank ℚ U) (hp : (A.submatrix id I).det ≠ 0)
    (hmem : ∀ i, (A.map (Int.castRingHom ℚ)).row i ∈ U) :
    span ℚ (Set.range (A.map (Int.castRingHom ℚ)).row) = U := by
  let M := A.map (Int.castRingHom ℚ)
  have hi : LinearIndependent ℚ Mᵀ.col := by
    apply (independent_iff_square Mᵀ).mpr
    refine ⟨I, ?_⟩
    rw [← transpose_submatrix, det_transpose]
    change ((A.submatrix id I).map fun x ↦ (x : ℚ)).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast hp
  apply eq_of_le_of_finrank_eq
  · apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hmem i
  · exact (finrank_span_eq_card hi).trans hd

end GroupOptimization.GeneralDeltaIP.Gain

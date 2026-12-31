import GeneralDeltaChallenges.Schur

/-! # Eliminating a private basis in a full minor

Elimination leaves the exterior columns unchanged. Every other remaining
column is obtained by padding its public residual with zeros.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Schur

open Matrix

variable {X Y : Type} {p t q : ℕ}

theorem det_block (A : Matrix (Fin p) X ℚ) (B : Matrix (Fin t) X ℚ)
    (C : Matrix (Fin t ⊕ Fin q) Y ℚ) (I : Fin p → X) (f : Fin t ⊕ Fin q → X ⊕ Y)
    (hI : (A.submatrix id I).det ≠ 0) :
    ((block A B C).submatrix id (Sum.elim (Sum.inl ∘ I) f)).det =
      (A.submatrix id I).det * ((remaining A B C I).submatrix id f).det := by
  let P := A.submatrix id I
  let R : Matrix (Fin t ⊕ Fin q) (Fin p) ℚ := fromRows (B.submatrix id I) 0
  let V : Matrix (Fin p) (X ⊕ Y) ℚ := fromCols A 0
  let W := fromCols (fromRows B (0 : Matrix (Fin q) X ℚ)) C
  have he : (block A B C).submatrix id (Sum.elim (Sum.inl ∘ I) f) =
      fromBlocks P (V.submatrix id f) R (W.submatrix id f) := by
    ext (i | i) (j | j)
    · rfl
    · simp [block, V]
      cases f j <;> rfl
    · cases i <;> rfl
    · simp [block, W]
      cases f j <;> rfl
  have hr : W - R * P⁻¹ * V = remaining A B C I := by
    unfold R V W
    rw [fromRows_mul, Matrix.zero_mul, mul_fromCols, Matrix.mul_zero, fromRows_mul,
      Matrix.zero_mul]
    ext (i | i) (j | j) <;> simp [remaining, residual, P]
  let _ : Invertible P := invertibleOfIsUnitDet P (isUnit_iff_ne_zero.mpr hI)
  rw [he, det_fromBlocks₁₁, invOf_eq_nonsing_inv, ← hr]
  rfl

end GroupOptimization.GeneralDeltaIP.Schur

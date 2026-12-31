import GeneralDeltaChallenges.ScaledChart

/-! # Pivot columns and row span of a scaled chart -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Submodule

variable {J E : Type} [Fintype J]

private theorem span_mul_le (L : Matrix J J ℚ) (M : Matrix J E ℚ) :
    span ℚ (Set.range (L * M).row) ≤ span ℚ (Set.range M.row) := by
  apply span_le.mpr
  rintro _ ⟨i, rfl⟩
  have he : (L * M).row i = ∑ j, L i j • M.row j := by
    funext e
    simp only [row_apply, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
    (subset_span (Set.mem_range_self j))

variable [DecidableEq J]

theorem chart_span (M : Matrix J E ℚ) (B : Matrix J J ℚ) (h : B.det ≠ 0)
    {c : ℚ} (hc : c ≠ 0) :
    span ℚ (Set.range (c • (B⁻¹ * M)).row) = span ℚ (Set.range M.row) := by
  apply le_antisymm
  · rw [← Matrix.smul_mul]
    exact span_mul_le _ _
  · have hs := span_mul_le (c⁻¹ • B) (c • (B⁻¹ * M))
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
      mul_nonsing_inv B (isUnit_iff_ne_zero.mpr h), Matrix.one_mul,
      inv_smul_smul₀ hc] at hs
    exact hs

theorem chart_pivot (M : Matrix J E ℚ) (I : J → E) (h : (M.submatrix id I).det ≠ 0)
    {P : Matrix J E ℤ} {d : ℕ}
    (hP : P.map (Int.castRingHom ℚ) = (d : ℚ) • ((M.submatrix id I)⁻¹ * M)) :
    P.submatrix id I = (d : ℤ) • 1 := by
  apply Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective
  change (P.submatrix id I).map (Int.castRingHom ℚ) = _
  rw [← submatrix_map, hP]
  change (d : ℚ) • ((M.submatrix id I)⁻¹ * M.submatrix id I) = _
  rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Int.coe_castRingHom,
    Int.cast_mul, Int.cast_natCast, Matrix.one_apply, apply_ite Int.cast, Int.cast_one,
    Int.cast_zero]

end GroupOptimization.GeneralDeltaIP.Gain

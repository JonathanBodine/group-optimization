import GeneralDeltaChallenges.ScaledChart

/-! # Clearing a pivot by its signed determinant

Cramer's rule expresses each numerator as a replacement minor. All full
minors may be bounded without any assumptions on the column indexing.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {J E : Type} [Fintype J] [DecidableEq J]

private theorem replacement (M : Matrix J E ℚ) (I : J → E) (i : J) (j : E) :
    ((M.submatrix id I).adjugate * M) i j =
      (M.submatrix id (Function.update I i j)).det := by
  let B := M.submatrix id I
  have he : B.updateCol i (M.col j) = M.submatrix id (Function.update I i j) := by
    ext k l
    simp only [updateCol_apply, B, submatrix_apply, Function.update_apply, id_eq, col_apply]
    split <;> rfl
  change (B.adjugate *ᵥ M.col j) i = _
  rw [← cramer_eq_adjugate_mulVec, cramer_apply, he]

theorem scaled_of_minors (A : Matrix J E ℤ) (I : J → E) (C : ℕ)
    (hcap : ∀ f : J → E, (A.submatrix id f).det.natAbs ≤ C)
    (hpivot : ((A.map (Int.castRingHom ℚ)).submatrix id I).det ≠ 0) :
    ∃ P : Matrix J E ℤ,
      P.map (Int.castRingHom ℚ) = (C.factorial : ℚ) •
        (((A.map (Int.castRingHom ℚ)).submatrix id I)⁻¹ * A.map (Int.castRingHom ℚ)) ∧
      ∀ i j, |P i j| ≤ ((C.factorial * C : ℕ) : ℤ) := by
  let M := A.map (Int.castRingHom ℚ)
  let d := (A.submatrix id I).det
  have cast_det (f : J → E) : ((A.submatrix id f).det : ℚ) = (M.submatrix id f).det :=
    Int.cast_det _
  have hd : d ≠ 0 := by
    have h : (d : ℚ) ≠ 0 := by rw [show (d : ℚ) = _ from cast_det I]; exact hpivot
    exact_mod_cast h
  have dvd : d ∣ (C.factorial : ℤ) :=
    Int.dvd_natCast.mpr (Nat.dvd_factorial (Int.natAbs_pos.mpr hd) (hcap I))
  obtain ⟨a, ha⟩ := dvd
  have hle : a.natAbs ≤ C.factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) (Int.dvd_natCast.mp ⟨d, ha.trans (mul_comm d a)⟩)
  have hc : (C.factorial : ℚ) = (M.submatrix id I).det * (a : ℚ) := by
    rw [← cast_det]
    exact_mod_cast ha
  have hn : (M.submatrix id I).det ≠ 0 := hpivot
  refine ⟨Matrix.of fun i j ↦ a * (A.submatrix id (Function.update I i j)).det, ?_, ?_⟩
  · change _ = (C.factorial : ℚ) • ((M.submatrix id I)⁻¹ * M)
    rw [inv_def, Ring.inverse_eq_inv, Matrix.smul_mul, smul_smul, hc,
      mul_comm _ (a : ℚ), mul_assoc, mul_inv_cancel₀ hn, mul_one]
    ext i j
    rw [Matrix.map_apply, of_apply, Int.coe_castRingHom, Matrix.smul_apply, smul_eq_mul,
      replacement, ← cast_det]
    exact Int.cast_mul _ _
  · intro i j
    rw [of_apply, ← Int.natCast_natAbs, Int.ofNat_le, Int.natAbs_mul]
    exact Nat.mul_le_mul hle (hcap _)

end GroupOptimization.GeneralDeltaIP.Gain

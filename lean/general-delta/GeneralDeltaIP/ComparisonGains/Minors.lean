import GeneralDeltaIP.Display.Ratios

/-! # A single nonzero minor controls every full minor

Cross multiplication of the normalized ratio gives an equality of
natural numbers. Its positive denominator can only decrease the bound.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Display Schur Cap

variable {ι E : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι E ℤ)

private theorem cast_minor_mem (I : ι → E) (hi : (M.submatrix id I).det ≠ 0) :
    ((M.submatrix id I).det.natAbs : ℚ) ∈ magnitudes (M.map (Int.castRingHom ℚ)) := by
  refine ⟨Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hi), I, ?_⟩
  rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_det]
  rfl

theorem full_minor_le_of_pivot [Fintype E] {C : ℕ}
    (hc : rho (space (M.map (Int.castRingHom ℚ))) ≤ C)
    (J : ι → E) (hj : (M.submatrix id J).det ≠ 0) (I : ι → E) :
    (M.submatrix id I).det.natAbs ≤ C * (M.submatrix id J).det.natAbs := by
  by_cases hi : (M.submatrix id I).det = 0
  · simp [hi]
  obtain ⟨a, ha, b, hb, he⟩ := ratio_of_magnitudes (cast_minor_mem M I hi) (cast_minor_mem M J hj)
  have h₁ := atMost_iff_spectrum.mp (rho_le_iff.mp hc) a ha
  have h₂ := pos_of_mem_spectrum hb
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hj))
    (Nat.cast_ne_zero.mpr h₂.ne')] at he
  have heq : (M.submatrix id I).det.natAbs * b = a * (M.submatrix id J).det.natAbs := by
    exact_mod_cast he
  exact (Nat.le_mul_of_pos_right _ h₂).trans (heq.le.trans (Nat.mul_le_mul_right _ h₁))

end GroupOptimization.GeneralDeltaIP.Gain

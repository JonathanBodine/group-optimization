import GeneralDeltaChallenges.Residual
import GeneralDeltaIP.Regularity.Lift
import GeneralDeltaIP.StackedBound.Pivot
import GeneralDeltaIP.Complement.Basic

/-!
# Restricting to a TU row basis

A unit column minor recovers integral coordinates for every discarded
row. At full gain rank the retained rows and the gain rows together
form a basis of the restricted row space.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.FullRestriction

open Matrix Module Cap

variable {N t h r : ℕ} {U : Matrix (Fin t) (Fin N) ℤ} {T : Matrix (Fin h) (Fin N) ℤ}

/-- A row basis of a TU matrix spans all of the rows over the integers. -/
theorem integral_factor (tu : U.IsTotallyUnimodular) (basis : Presents U (rowSpace T)) :
    ∃ C : Matrix (Fin h) (Fin t) ℤ, T = C * U := by
  obtain ⟨I, hi⟩ := basis.exists_ne_zero
  let P := U.submatrix id I
  have unit : IsUnit P.det := by
    apply Int.isUnit_iff_natAbs_eq.mpr
    refine le_antisymm ?_ (Nat.pos_of_ne_zero hi)
    obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff_fintype _).mp tu (Fin t) id I
    unfold P
    rw [← hs]
    cases s <;> decide
  obtain ⟨A, ha⟩ := Cap.factor basis.2.ge
  have sub : (T.submatrix id I).map (Int.castRingHom ℚ) = A * P.map (Int.castRingHom ℚ) := by
    change (T.map (Int.castRingHom ℚ)).submatrix id I = _
    rw [ha, submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id]
    rfl
  let C := T.submatrix id I * P⁻¹
  have hc : C.map (Int.castRingHom ℚ) = A := by
    unfold C
    rw [Matrix.map_mul, sub, Matrix.mul_assoc, ← Matrix.map_mul, mul_nonsing_inv P unit]
    simp
  refine ⟨C, Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective ?_⟩
  change T.map (Int.castRingHom ℚ) = (C * U).map (Int.castRingHom ℚ)
  rw [Matrix.map_mul, hc, ha]

theorem pivot (W : Matrix (Fin r) (Fin N) ℤ) (basis : Presents U (rowSpace T))
    (rank : finrank ℚ ↥(rowSpace T ⊔ rowSpace W) - finrank ℚ ↥(rowSpace T) = r) :
    ∃ I, ((fromRows U W).submatrix id I).det ≠ 0 := by
  have dim := Submodule.finrank_mono
    (show rowSpace T ≤ rowSpace T ⊔ rowSpace W from le_sup_left)
  have pres : Presents (stack U W) (rowSpace T ⊔ rowSpace W) := by
    have span := Complement.stack_space U W
    rw [basis.2] at span
    refine ⟨?_, span⟩
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
    change t + r = finrank ℚ (rowSpace (stack U W))
    rw [span]
    have := basis.dim
    omega
  obtain ⟨I, hi⟩ := pres.exists_ne_zero
  exact ⟨I ∘ finSumFinEquiv, by rw [StackedBound.pivot_det]; exact Int.natAbs_ne_zero.mp hi⟩

end GroupOptimization.GeneralDeltaIP.Gain.FullRestriction

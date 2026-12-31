import GeneralDeltaIP.Binary.Duality
import GeneralDeltaIP.Saturation.Basis

/-!
# Orthogonal complements commute with saturated reduction

As in fact a590f58fcafc01a3, orthogonality descends directly on integral
lifts. Dimension preservation supplies the reverse containment.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Saturation

open Binary

variable {ι : Type} [Fintype ι]

/-- Orthogonality of integral words over the rationals survives reduction. -/
theorem dotProduct_modTwo_eq_zero {z w : ι → ℤ}
    (h : (fun i => (z i : ℚ)) ⬝ᵥ (fun i => (w i : ℚ)) = 0) :
    (fun i => (z i : ZMod 2)) ⬝ᵥ (fun i => (w i : ZMod 2)) = 0 := by
  have hz : z ⬝ᵥ w = 0 := by
    apply Int.cast_injective (α := ℚ)
    simpa [dotProduct] using h
  simpa [dotProduct] using congrArg (Int.cast (R := ZMod 2)) hz

theorem modTwo_dual_le (L : Submodule ℚ (ι → ℚ)) :
    modTwo (dual L) ≤ dual (modTwo L) := by
  rintro _ ⟨w, hw, rfl⟩
  apply mem_dual.mpr
  rintro _ ⟨z, hz, rfl⟩
  exact dotProduct_modTwo_eq_zero (mem_dual.mp (mem_integralPoints.mp hw) _ hz)

@[simp] theorem modTwo_dual (L : Submodule ℚ (ι → ℚ)) :
    modTwo (dual L) = dual (modTwo L) := by
  apply Submodule.eq_of_le_of_finrank_eq (modTwo_dual_le L)
  simp [finrank_dual]

end GroupOptimization.GeneralDeltaIP.Saturation

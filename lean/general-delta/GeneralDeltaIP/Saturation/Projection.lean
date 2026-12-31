import GeneralDeltaIP.Binary.Projection
import GeneralDeltaIP.Saturation.Duality

/-!
# Projection and section of saturated reductions

The two natural inclusions point in opposite directions. Their codimensions
agree by rank-nullity, and both vanish precisely at full projected rank
(fact e001c5d5dcba9a11).
-/

set_option autoImplicit false

open Module

namespace GroupOptimization.GeneralDeltaIP.Saturation

open Binary

variable {ι : Type} (L : Submodule ℚ (ι → ℚ)) (S : Set ι)

theorem project_modTwo_le : project (modTwo L) S ≤ modTwo (project L S) := by
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  exact mem_modTwo.mpr ⟨fun i : S => z i, mem_project.mpr ⟨_, mem_integralPoints.mp hz, rfl⟩, rfl⟩

variable [Fintype ι]

theorem modTwo_sectionSpace_le : modTwo (sectionSpace L S) ≤ sectionSpace (modTwo L) S := by
  classical
  rw [← dual_le_dual_iff, ← modTwo_dual, dual_sectionSpace, dual_sectionSpace, ← modTwo_dual]
  exact project_modTwo_le (dual L) S

theorem finrank_project_modTwo_le :
    finrank (ZMod 2) (project (modTwo L) S) ≤ finrank ℚ (project L S) := by
  classical
  simpa using Submodule.finrank_mono (project_modTwo_le L S)

theorem finrank_sectionSpace_modTwo_ge :
    finrank ℚ (sectionSpace L S) ≤ finrank (ZMod 2) (sectionSpace (modTwo L) S) := by
  classical
  simpa using Submodule.finrank_mono (modTwo_sectionSpace_le L S)

/-- The gain in the section on one shore equals the rank loss on the other. -/
theorem sectionSpace_gain_eq_project_loss :
    finrank (ZMod 2) (sectionSpace (modTwo L) S) - finrank ℚ (sectionSpace L S) =
      finrank ℚ (project L Sᶜ) - finrank (ZMod 2) (project (modTwo L) Sᶜ) := by
  have h := finrank_sectionSpace_add_finrank_project (modTwo L) S
  rw [finrank_modTwo] at h
  have := finrank_sectionSpace_add_finrank_project L S
  omega

theorem project_modTwo_eq_iff :
    project (modTwo L) S = modTwo (project L S) ↔
      finrank (ZMod 2) (project (modTwo L) S) = finrank ℚ (project L S) := by
  classical
  rw [← finrank_modTwo (project L S)]
  exact ⟨congrArg (fun U : Submodule (ZMod 2) (S → ZMod 2) => finrank (ZMod 2) U),
    Submodule.eq_of_le_of_finrank_eq (project_modTwo_le L S)⟩

theorem modTwo_sectionSpace_eq_iff :
    modTwo (sectionSpace L S) = sectionSpace (modTwo L) S ↔
      project (modTwo L) Sᶜ = modTwo (project L Sᶜ) := by
  classical
  rw [project_modTwo_eq_iff]
  have h := sectionSpace_gain_eq_project_loss L S
  have := finrank_sectionSpace_modTwo_ge L S
  have := finrank_project_modTwo_le L Sᶜ
  constructor
  · intro he
    rw [← he, finrank_modTwo] at h
    omega
  · intro he
    apply Submodule.eq_of_le_of_finrank_eq (modTwo_sectionSpace_le L S)
    rw [finrank_modTwo]
    omega

end GroupOptimization.GeneralDeltaIP.Saturation

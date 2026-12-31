import GeneralDeltaIP.Regularity.Distance
import GeneralDeltaIP.Regularity.Lift
import GeneralDeltaIP.Saturation.Regular
import GeneralDeltaIP.Saturation.RankLoss
import GeneralDeltaIP.Cap.Descent

/-! # Regularity under duality and coordinate minors

We use cap-one rational lifts throughout, so closure needs no independent
matroid representation theorem.
-/

namespace GroupOptimization.GeneralDeltaIP

open Binary Saturation Module

variable {ι : Type} [Fintype ι]

namespace Binary

variable {U : Submodule (ZMod 2) (ι → ZMod 2)}

/-- A regular binary space is precisely a saturated reduction at cap one. -/
theorem regular_iff_lift :
    Regular U ↔ ∃ L : Submodule ℚ (ι → ℚ), Cap.AtMost L 1 ∧ modTwo L = U := by
  refine ⟨Regular.exists_lift,?_⟩
  rintro ⟨_,h,rfl⟩
  exact regular_modTwo_of_atMost_one h

theorem Regular.dual (h : Regular U) : Regular (Binary.dual U) := by
  obtain ⟨L,hL,rfl⟩ := h.exists_lift
  rw [← modTwo_dual]
  exact regular_modTwo_of_atMost_one (Cap.atMost_dual_iff.mpr hL)

@[simp] theorem regular_dual_iff : Regular (dual U) ↔ Regular U :=
  ⟨fun h ↦ by simpa using h.dual,Regular.dual⟩

theorem Regular.project (h : Regular U) (S : Set ι) : Regular (Binary.project U S) := by
  classical
  obtain ⟨L,hL,rfl⟩ := h.exists_lift
  rw [project_modTwo_of_atMost_one hL]
  exact regular_modTwo_of_atMost_one (hL.project S)

theorem Regular.sectionSpace (h : Regular U) (S : Set ι) :
    Regular (Binary.sectionSpace U S) := by
  classical
  rw [← regular_dual_iff,dual_sectionSpace]
  exact h.dual.project S

variable (U)

theorem regularDistance_dual_le : regularDistance (dual U) ≤ regularDistance U := by
  obtain ⟨R,hR,he⟩ := exists_closest U
  exact (hR.dual.bound _).trans_eq ((distance_dual U R).trans he)

@[simp] theorem regularDistance_dual : regularDistance (dual U) = regularDistance U :=
  le_antisymm (regularDistance_dual_le U)
    (by simpa using regularDistance_dual_le (dual U))

theorem regularDistance_le_corank :
    regularDistance U ≤ Fintype.card ι - finrank (ZMod 2) U := by
  rw [← finrank_dual,← regularDistance_dual]
  exact regularDistance_le_finrank _

theorem regularDistance_project_le (S : Set ι) :
    regularDistance (project U S) ≤ regularDistance U := by
  obtain ⟨R,hR,he⟩ := exists_closest U
  exact ((hR.project S).bound _).trans ((distance_project_le U R S).trans_eq he)

theorem regularDistance_sectionSpace_le (S : Set ι) :
    regularDistance (sectionSpace U S) ≤ regularDistance U := by
  obtain ⟨R,hR,he⟩ := exists_closest U
  exact ((hR.sectionSpace S).bound _).trans ((distance_sectionSpace_le U R S).trans_eq he)

end Binary

@[simp] theorem d₂_dual (L : Submodule ℚ (ι → ℚ)) : d₂ (dual L) = d₂ L := by
  simp [d₂]

theorem d₂_eq_zero_of_cap_one {L : Submodule ℚ (ι → ℚ)} (h : Cap.AtMost L 1) :
    d₂ L = 0 :=
  (regular_modTwo_of_atMost_one h).zero

/-- The structural theorem at the first determinant bound. -/
theorem boundedDistanceAt_one : BoundedDistanceAt 1 :=
  ⟨0,fun _ h ↦ (d₂_eq_zero_of_cap_one h).le⟩

end GroupOptimization.GeneralDeltaIP

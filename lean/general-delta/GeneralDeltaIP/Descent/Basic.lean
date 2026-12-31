import GeneralDeltaIP.Descent.Cap
import GeneralDeltaIP.Binary.CutOrder
import GeneralDeltaIP.Sum.Distance

/-! # Descent on both shores of a cut

Compare the original reduction with the sums of separately saturated
projections and sections. Both inclusions have gap exactly the rational
cut order, even if the binary cut order is smaller.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP

open Binary Cap Saturation Module

variable {ι : Type}

namespace Binary

variable {K : Type} [Field K] (U : Submodule K (ι → K)) (S : Set ι)

theorem le_cutSum_project : U ≤ cutSum S (project U S) (project U Sᶜ) :=
  fun x hx ↦ mem_cutSum.mpr ⟨mem_project.mpr ⟨x, hx, rfl⟩, mem_project.mpr ⟨x, hx, rfl⟩⟩

theorem cutSum_sectionSpace_le : cutSum S (sectionSpace U S) (sectionSpace U Sᶜ) ≤ U := by
  intro x hx
  obtain ⟨h₁, h₂⟩ := mem_cutSum.mp hx
  obtain ⟨y, hy, hy₀, hyx⟩ := mem_sectionSpace.mp h₁
  obtain ⟨z, hz, hz₀, hzx⟩ := mem_sectionSpace.mp h₂
  have he : x = y + z := by
    funext i
    rw [Pi.add_apply]
    by_cases hi : i ∈ S
    · have hz' : z i = 0 := congrFun hz₀ ⟨i, fun hn ↦ hn hi⟩
      rw [hz', add_zero]
      exact (congrFun hyx ⟨i, hi⟩).symm
    · have hy' : y i = 0 := congrFun hy₀ ⟨i, hi⟩
      rw [hy', zero_add]
      exact (congrFun hzx ⟨i, hi⟩).symm
  exact he.symm ▸ U.add_mem hy hz

end Binary

variable (L : Submodule ℚ (ι → ℚ)) (S : Set ι)

theorem modTwo_le_cutSum_project :
    modTwo L ≤ cutSum S (modTwo (project L S)) (modTwo (project L Sᶜ)) := by
  intro x hx
  obtain ⟨h₁, h₂⟩ := mem_cutSum.mp (le_cutSum_project (modTwo L) S hx)
  exact mem_cutSum.mpr ⟨project_modTwo_le L S h₁, project_modTwo_le L Sᶜ h₂⟩

variable [Fintype ι]

theorem cutSum_sectionSpace_le_modTwo :
    cutSum S (modTwo (sectionSpace L S)) (modTwo (sectionSpace L Sᶜ)) ≤ modTwo L := by
  intro x hx
  obtain ⟨h₁, h₂⟩ := mem_cutSum.mp hx
  exact cutSum_sectionSpace_le (modTwo L) S
    (mem_cutSum.mpr ⟨modTwo_sectionSpace_le L S h₁, modTwo_sectionSpace_le L Sᶜ h₂⟩)

theorem distance_cutSum_project :
    distance (modTwo L) (cutSum S (modTwo (project L S)) (modTwo (project L Sᶜ))) =
      cutOrder L S := by
  classical
  rw [distance_of_le (modTwo_le_cutSum_project L S), finrank_cutSum,
    finrank_modTwo, finrank_modTwo, finrank_modTwo, cutOrder]

theorem distance_cutSum_sectionSpace :
    distance (modTwo L) (cutSum S (modTwo (sectionSpace L S)) (modTwo (sectionSpace L Sᶜ))) =
      cutOrder L S := by
  classical
  rw [distance_comm, distance_of_le (cutSum_sectionSpace_le_modTwo L S), finrank_cutSum,
    finrank_modTwo, finrank_modTwo, finrank_modTwo]
  have := finrank_sectionSpace_add_finrank_project L S
  have h := cutOrder_add_finrank_sectionSpace L Sᶜ
  rw [cutOrder_compl] at h
  omega

theorem d₂_le_project_add_cutOrder :
    d₂ L ≤ d₂ (project L S) + d₂ (project L Sᶜ) + cutOrder L S := by
  rw [add_comm _ (cutOrder L S), ← distance_cutSum_project]
  exact (regularDistance_triangle _ _).trans
    (Nat.add_le_add_left (regularDistance_cutSum_le S _ _) _)

theorem d₂_le_sectionSpace_add_cutOrder :
    d₂ L ≤ d₂ (sectionSpace L S) + d₂ (sectionSpace L Sᶜ) + cutOrder L S := by
  rw [add_comm _ (cutOrder L S), ← distance_cutSum_sectionSpace]
  exact (regularDistance_triangle _ _).trans
    (Nat.add_le_add_left (regularDistance_cutSum_le S _ _) _)

/-- Both cap products, both distance recurrences and the strict alternative
in the Descent paragraph of c388fcad589b5103. -/
theorem descentAlternative : DescentAlternative :=
  fun L S ↦ ⟨rho_project_mul_section_compl_le L S, rho_project_mul_section_le L S,
    d₂_le_project_add_cutOrder L S, d₂_le_sectionSpace_add_cutOrder L S,
    descent_alternative L S⟩

end GroupOptimization.GeneralDeltaIP

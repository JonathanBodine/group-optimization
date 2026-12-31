import GeneralDeltaIP.Binary.CutOrder

/-! # Restriction of a single cut to surviving labels

The original projected words map onto the new projection, and supported
words map into the new section. Hence the dimension gap cannot grow.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Binary

variable {K ι : Type} [Field K] [Fintype ι] (U : Submodule K (ι → K))
variable (S X : Set ι) [Fintype S]

theorem cutOrder_project_le :
    cutOrder (project U S) (Subtype.val ⁻¹' X) ≤ cutOrder U X := by
  classical
  let T : Set S := Subtype.val ⁻¹' X
  let f : (X → K) →ₗ[K] (T → K) :=
    { toFun := fun x i ↦ x ⟨i.val.val,i.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hp : (project U X).map f = project (project U S) T := by
    rw [project,project,project,← Submodule.map_comp,← Submodule.map_comp]
    rfl
  have hs : (sectionSpace U X).map f ≤ sectionSpace (project U S) T := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hz,rfl⟩ := mem_sectionSpace.mp hx
    refine mem_sectionSpace.mpr ⟨_,mem_project.mpr ⟨y,hy,rfl⟩,?_,rfl⟩
    funext i
    exact congrFun hz ⟨i.val.val,i.property⟩
  have h := distance_map_le (sectionSpace U X) (project U X) f
  rw [hp,distance_of_le (hs.trans (sectionSpace_le_project _ _))] at h
  rw [cutOrder_eq_distance,cutOrder_eq_distance,distance_of_le (sectionSpace_le_project _ _)]
  exact (Nat.sub_le_sub_left (Submodule.finrank_mono hs) _).trans h

theorem cutOrder_section_le :
    cutOrder (sectionSpace U S) (Subtype.val ⁻¹' X) ≤ cutOrder U X := by
  rw [← cutOrder_dual,dual_sectionSpace,← cutOrder_dual U X]
  exact cutOrder_project_le (dual U) S X

end GroupOptimization.GeneralDeltaIP.Binary

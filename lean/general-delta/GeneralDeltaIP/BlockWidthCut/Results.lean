import GeneralDeltaChallenges.BlockWidthRestrict
import GeneralDeltaIP.Trace.Basic

/-! # Cut order on the cells retained by a projection -/

namespace GroupOptimization.GeneralDeltaIP.BlockWidth

open Binary Grid Mark Module
open scoped Classical

theorem withinCut : WithinCut := by
  intro E C _ U t X A
  have rank (B : Set C) :
      finrank (ZMod 2) (project (project U (t ⁻¹' X)) (within t X ⁻¹' B)) =
        rk U (t ⁻¹' (X ∩ B)) := by
    let f : ↥(within t X ⁻¹' B) → E := fun i ↦ i.val.val
    have image : t ⁻¹' (X ∩ B) = Set.range f := by
      ext i
      constructor
      · rintro ⟨hi,hb⟩
        exact ⟨⟨⟨i,hi⟩,hb⟩,rfl⟩
      rintro ⟨j,rfl⟩
      exact ⟨j.val.property,j.property⟩
    rw [rk,image,Trace.finrank_project_range,project,project,← Submodule.map_comp]
    rfl
  have cover : t ⁻¹' (X ∩ A) ∪ t ⁻¹' (X ∩ Aᶜ) = t ⁻¹' X := by
    rw [← Set.preimage_union,← Set.inter_union_distrib_left,Set.union_compl_self,Set.inter_univ]
  rw [cutOrder,overlap,cover,rank A,← Set.preimage_compl,rank Aᶜ]
  rfl

end GroupOptimization.GeneralDeltaIP.BlockWidth

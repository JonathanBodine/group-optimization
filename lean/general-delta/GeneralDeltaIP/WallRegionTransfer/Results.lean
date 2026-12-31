import GeneralDeltaChallenges.WallRegionTransfer
import GeneralDeltaIP.GridDepend.Results

/-! # Transferring separation and masks via the overlap of whole pieces -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Binary Mark Block Relations

theorem zeroOverlap : ZeroOverlap := by
  intro E _ U S T
  constructor
  · intro apart
    have eq : project (center U T) S = project U S := by
      refine le_antisymm (project_mono inf_le_left _) ?_
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy,same,zero⟩ := apart x hx
      refine mem_project.mpr ⟨y,⟨hy,LinearMap.mem_ker.mpr ?_⟩,?_⟩
      · exact funext fun i ↦ zero i i.property
      exact funext fun i ↦ same i i.property
    rw [Grid.overlap_zero_iff,← Outside.pin_rank]
    unfold rk
    rw [eq]
  intro zero x hx
  have read : restrictCoords (ZMod 2) S x ∈ project (center U T) S := by
    rw [Grid.project_center_of_overlap zero]
    exact mem_project.mpr ⟨x,hx,rfl⟩
  obtain ⟨y,⟨hy,pins⟩,eq⟩ := mem_project.mp read
  exact ⟨y,hy,fun e he ↦ congrFun eq ⟨e,he⟩,
    fun e he ↦ congrFun (LinearMap.mem_ker.mp pins) ⟨e,he⟩⟩

theorem sameApart : SameApart := by
  intro E M C _ _ U V t s same X Y dis
  rw [zeroOverlap,zeroOverlap,same X Y dis]

private theorem mask_iff_apart {E : Type} (U : Space E) (D A : Set E) :
    Mask U D A ↔ Apart U (D ∩ A) (D ∩ Aᶜ) := by
  constructor
  · intro mask x hx
    obtain ⟨y,hy,eq⟩ := mask x hx
    exact ⟨y,hy,fun e he ↦ (eq e he.1).trans (Set.indicator_of_mem he.2 _),
      fun e he ↦ (eq e he.1).trans (Set.indicator_of_notMem he.2 _)⟩
  intro apart x hx
  obtain ⟨y,hy,same,zero⟩ := apart x hx
  refine ⟨y,hy,?_⟩
  intro e he
  by_cases hit : e ∈ A
  · rw [Set.indicator_of_mem hit,same e ⟨he,hit⟩]
  rw [Set.indicator_of_notMem hit,zero e ⟨he,hit⟩]

theorem sameMask : SameMask := by
  intro E M C _ _ U V t s same X Y
  rw [mask_iff_apart,mask_iff_apart]
  exact sameApart U V t s same (X ∩ Y) (X ∩ Yᶜ)
    (Set.disjoint_left.mpr fun _ left right ↦ right.2 left.2)

end GroupOptimization.GeneralDeltaIP.WallRegion

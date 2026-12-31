import GeneralDeltaChallenges.WallRegionMask
import GeneralDeltaIP.DeviceWords.Basic
import GeneralDeltaIP.Grid.Bounds
import GeneralDeltaIP.GridTransfer.Minor
import GeneralDeltaIP.Binary.Projection

/-! # Mask and width transport through protected projections -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Binary Relations Replication Clique
open scoped Classical

theorem closedMask : ClosedMask := by
  intro E U D A
  have same (x : Bits E) : (Subtype.val ⁻¹' A).indicator (restrictCoords (ZMod 2) D x) =
      restrictCoords (ZMod 2) D (A.indicator x) := by
    funext i
    by_cases h : i.val ∈ A <;> simp [restrictCoords,Set.indicator,h]
  constructor
  · rintro mask _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,eq⟩ := mask x hx
    rw [same]
    exact mem_project.mpr ⟨y,hy,funext fun i ↦ eq i i.property⟩
  intro closed x hx
  have mem := closed _ (mem_project.mpr ⟨x,hx,rfl⟩)
  rw [same] at mem
  obtain ⟨y,hy,eq⟩ := mem_project.mp mem
  exact ⟨y,hy,fun e he ↦ congrFun eq ⟨e,he⟩⟩

variable {E : Type} {U : Space E} {A D : Set E}

/-- Separation from the exterior allows a lift supported inside the larger set. -/
private theorem section_read (sub : A ⊆ D) (apart : Apart U A Dᶜ) :
    copies (sectionSpace U D) (Set.inclusion sub) = project U A := by
  apply le_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,hx,_,rfl⟩ := mem_sectionSpace.mp hz
    exact mem_project.mpr ⟨x,hx,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,eq,zero⟩ := apart x hx
  exact mem_copies.mpr ⟨_,mem_sectionSpace.mpr
    ⟨y,hy,funext fun i ↦ zero i i.property,rfl⟩,funext fun i ↦ eq i i.property⟩

private theorem project_width [Fintype E] {V : Space D} (sub : A ⊆ D)
    (eq : copies V (Set.inclusion sub) = project U A) :
    branchWidth (project U A) ≤ branchWidth V := by
  rw [← eq]
  exact ((Minor.refl : Minor V V).has.read_inj (Set.inclusion_injective sub)).branchWidth_le

theorem stable : Stable := by
  intro E _ U L D A polarity sub apart
  rcases polarity with rfl | rfl
  · refine ⟨fun S mask x hx ↦ ?_,project_width sub ?_⟩
    · obtain ⟨y,hy,eq⟩ := mask x hx
      exact ⟨y,hy,fun e he ↦ eq e (sub he)⟩
    exact copies_comp L Subtype.val (Set.inclusion sub)
  have eq : dual (project (dual U) D) = sectionSpace U D := by rw [dual_project,dual_dual]
  have read := section_read sub apart
  constructor
  · intro S mask
    have closed := (closedMask _ _ _).mp mask
    have inside : ClosedOn (sectionSpace U D) (Subtype.val ⁻¹' S) := by
      rw [← eq]
      intro x hx
      refine mem_dual.mpr fun y hy ↦ ?_
      rw [Device.Words.dot]
      exact mem_dual.mp hx _ (closed y hy)
    rw [closedMask,← read]
    rintro _ ⟨x,hx,rfl⟩
    refine mem_copies.mpr ⟨_,inside x hx,?_⟩
    funext i
    by_cases h : i.val ∈ S <;> simp [Set.indicator,Set.inclusion,h]
  rw [← branchWidth_dual (project (dual U) D),eq]
  exact project_width sub read

end GroupOptimization.GeneralDeltaIP.WallRegion

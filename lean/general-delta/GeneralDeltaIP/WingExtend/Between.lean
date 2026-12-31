import GeneralDeltaChallenges.WingRebuild
import GeneralDeltaIP.WingChop.Results

/-! # Surviving shores after deleting and pinning

On a disjoint shore the projection can only shrink, and every supported
word survives without change.
-/

namespace GroupOptimization.GeneralDeltaIP.Wing

open Binary Function

variable {ι : Type}

theorem supported_chop {B : Submodule (ZMod 2) (ι → ZMod 2)} {Y Z D : Set ι}
    (h : Disjoint D (Y ∪ Z)) {x : ι → ZMod 2} (hx : x ∈ B) (sub : support x ⊆ D) :
    x ∈ chop B Y Z := by
  have zero (i : ι) (hi : i ∈ Y ∪ Z) : x i = 0 :=
    by_contra fun ne ↦ Set.disjoint_left.mp h (sub ne) hi
  refine mem_chop.mpr ⟨x,hx,fun i hi ↦ zero i (.inr hi),?_⟩
  funext i
  by_cases hi : i ∈ Y
  · simp [hi,zero i (.inl hi)]
  exact Set.indicator_of_mem hi x

theorem between_chop (B : Submodule (ZMod 2) (ι → ZMod 2)) (Y Z D : Set ι)
    (h : Disjoint D (Y ∪ Z)) : Between B (chop B Y Z) D := by
  constructor
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_project.mp hw
    obtain ⟨y,hy,_,rfl⟩ := mem_chop.mp hx
    refine mem_project.mpr ⟨y,hy,?_⟩
    funext i
    have live : i.val ∈ Yᶜ := fun hi ↦ Set.disjoint_left.mp h i.property (.inl hi)
    exact (Set.indicator_of_mem live y).symm
  intro w hw
  obtain ⟨x,hx,pin,rfl⟩ := mem_sectionSpace.mp hw
  have sub : support x ⊆ D := fun i ne ↦ by_contra fun out ↦ ne (congrFun pin ⟨i,out⟩)
  exact mem_sectionSpace.mpr ⟨x,supported_chop h hx sub,pin,rfl⟩

end GroupOptimization.GeneralDeltaIP.Wing

import GeneralDeltaChallenges.WingPin
import GeneralDeltaIP.Sum.Distance
import GeneralDeltaIP.Regularity.Closure

/-! # Pinned and projected words on the original labels

Both operations retain zero labels. In particular the pinned space is
the section padded with a zero summand, which cannot increase distance
to regularity.
-/

namespace GroupOptimization.GeneralDeltaIP.Wing

open Block Binary
open scoped Classical

variable {ι : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)} {Z D : Set ι}
    {x : ι → ZMod 2}

theorem mem_center_iff :
    x ∈ center U Z ↔ x ∈ U ∧ ∀ i ∈ Z, x i = 0 := by
  rw [center,Submodule.mem_inf,LinearMap.mem_ker]
  exact and_congr_right fun _ ↦ ⟨fun h i hi ↦ congrFun h ⟨i,hi⟩,
    fun h ↦ funext fun i ↦ h i i.property⟩

theorem mem_keep_iff :
    x ∈ keep U D ↔ ∃ z ∈ U, D.indicator z = x := by
  rw [keep,mem_cutSum,Submodule.mem_bot,mem_project]
  constructor
  · rintro ⟨⟨z,hz,eq⟩,zero⟩
    refine ⟨z,hz,?_⟩
    funext i
    by_cases hi : i ∈ D
    · exact (Set.indicator_of_mem hi z).trans (congrFun eq ⟨i,hi⟩)
    exact (Set.indicator_of_notMem hi z).trans (congrFun zero ⟨i,hi⟩).symm
  rintro ⟨z,hz,rfl⟩
  exact ⟨⟨z,hz,funext fun i ↦ (Set.indicator_of_mem i.property z).symm⟩,
    funext fun i ↦ Set.indicator_of_notMem i.property z⟩

namespace Cost

theorem center_eq (U : Submodule (ZMod 2) (ι → ZMod 2)) (S : Set ι) :
    center U Sᶜ = cutSum S (sectionSpace U S) ⊥ := by
  ext y
  rw [center,Submodule.mem_inf,LinearMap.mem_ker,mem_cutSum,Submodule.mem_bot]
  constructor
  · exact fun h ↦ ⟨mem_sectionSpace.mpr ⟨y,h.1,h.2,rfl⟩,h.2⟩
  rintro ⟨hs,hc⟩
  obtain ⟨z,hz,zero,eq⟩ := mem_sectionSpace.mp hs
  have same : z = y := by
    funext i
    by_cases hi : i ∈ S
    · exact congrFun eq ⟨i,hi⟩
    exact congrFun (zero.trans hc.symm) ⟨i,hi⟩
  exact ⟨same ▸ hz,hc⟩

theorem center_regular {S : Set ι} (h : Regular (sectionSpace U S)) :
    Regular (center U Sᶜ) := by
  rw [center_eq]
  exact h.cutSum regular_bot

theorem keep_project (U : Submodule (ZMod 2) (ι → ZMod 2)) {S D : Set ι} (sub : D ⊆ S) :
    project (keep U S) D = project U D := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨z,hz,rfl⟩ := mem_keep_iff.mp hx
    exact mem_project.mpr ⟨z,hz,funext fun i ↦ (Set.indicator_of_mem (sub i.property) z).symm⟩
  rintro ⟨x,hx,rfl⟩
  exact mem_project.mpr ⟨_,mem_keep_iff.mpr ⟨x,hx,rfl⟩,
    funext fun i ↦ Set.indicator_of_mem (sub i.property) x⟩

end Cost

theorem center_distance [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)) (Z : Set ι) :
    regularDistance (center U Z) ≤ regularDistance U := by
  have h := regularDistance_cutSum_le Zᶜ (sectionSpace U Zᶜ) ⊥
  rw [← Cost.center_eq,compl_compl,regular_bot.zero,add_zero] at h
  exact h.trans (regularDistance_sectionSpace_le U Zᶜ)

end GroupOptimization.GeneralDeltaIP.Wing

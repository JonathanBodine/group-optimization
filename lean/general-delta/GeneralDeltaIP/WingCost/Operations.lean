import GeneralDeltaIP.WingCost.Basic
import GeneralDeltaIP.Binary.CutOrder

/-! # Moving disjoint pins past deletion

Pinning a retained coordinate commutes with deletion. For a section
after deletion, the discarded coordinates may carry arbitrary values
in the original word, so the corresponding original section includes
the discarded shore.
-/

namespace GroupOptimization.GeneralDeltaIP.Wing.Cost

open Block Binary
open scoped Classical

variable {ι : Type} (U : Submodule (ZMod 2) (ι → ZMod 2)) {D S Y Z : Set ι}

theorem commute (sub : Z ⊆ S) :
    keep (center U Z) S = center (keep U S) Z := by
  ext x
  rw [mem_keep_iff,mem_center_iff,mem_keep_iff]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨hu,zero⟩ := mem_center_iff.mp hz
    exact ⟨⟨z,hu,rfl⟩,fun i hi ↦ (Set.indicator_of_mem (sub hi) z).trans (zero i hi)⟩
  rintro ⟨⟨z,hz,rfl⟩,zero⟩
  exact ⟨z,mem_center_iff.mpr ⟨hz,fun i hi ↦
    (Set.indicator_of_mem (sub hi) z).symm.trans (zero i hi)⟩,rfl⟩

theorem section_center (dis : Disjoint D Z) :
    sectionSpace (center U Z) D = sectionSpace U D := by
  refine le_antisymm (sectionSpace_mono inf_le_left _) ?_
  intro y hy
  obtain ⟨z,hz,zero,rfl⟩ := mem_sectionSpace.mp hy
  refine mem_sectionSpace.mpr ⟨z,mem_center_iff.mpr ⟨hz,?_⟩,zero,rfl⟩
  exact fun i hi ↦ congrFun zero ⟨i,fun hd ↦ Set.disjoint_left.mp dis hd hi⟩

theorem section_keep (dis : Disjoint D Y) :
    sectionSpace (keep U Yᶜ) D = project (center U (D ∪ Y)ᶜ) D := by
  have sub (i) (hi : i ∈ D) : i ∈ Yᶜ := Set.disjoint_left.mp dis hi
  ext y
  constructor
  · intro hy
    obtain ⟨z,hz,zero,rfl⟩ := mem_sectionSpace.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_keep_iff.mp hz
    refine mem_project.mpr ⟨x,mem_center_iff.mpr ⟨hx,?_⟩,?_⟩
    · intro i hi
      have hit : i ∈ Yᶜ := fun mem ↦ hi (Or.inr mem)
      exact (Set.indicator_of_mem hit x).symm.trans
        (congrFun zero ⟨i,fun mem ↦ hi (Or.inl mem)⟩)
    exact funext fun i ↦ (Set.indicator_of_mem (sub _ i.property) x).symm
  rintro ⟨x,hx,rfl⟩
  obtain ⟨hu,zero⟩ := mem_center_iff.mp hx
  refine mem_sectionSpace.mpr ⟨_,mem_keep_iff.mpr ⟨x,hu,rfl⟩,?_,
    funext fun i ↦ Set.indicator_of_mem (sub _ i.property) x⟩
  funext i
  by_cases hit : i.val ∈ Yᶜ
  · refine (Set.indicator_of_mem hit x).trans (zero i ?_)
    exact fun h ↦ h.elim i.property hit
  exact Set.indicator_of_notMem hit x

theorem section_regular [Fintype ι] (dis : Disjoint D Y) (h : Regular (sectionSpace U (D ∪ Y))) :
    Regular (sectionSpace (keep U Yᶜ) D) := by
  rw [section_keep U dis]
  exact (center_regular h).project D

theorem order_keep [Fintype ι] (dis : Disjoint D Y) :
    cutOrder (keep U Yᶜ) D ≤ cutOrder U D := by
  have sub : D ⊆ Yᶜ := fun _ hi ↦ Set.disjoint_left.mp dis hi
  have inc : sectionSpace U D ≤ sectionSpace (keep U Yᶜ) D := by
    rw [section_keep U dis]
    intro y hy
    obtain ⟨x,hx,zero,rfl⟩ := mem_sectionSpace.mp hy
    exact mem_project.mpr ⟨x,mem_center_iff.mpr ⟨hx,fun i hi ↦
      congrFun zero ⟨i,fun hd ↦ hi (Or.inl hd)⟩⟩,rfl⟩
  have h := cutOrder_add_finrank_sectionSpace (keep U Yᶜ) D
  rw [keep_project U sub] at h
  have := Submodule.finrank_mono inc
  have := cutOrder_add_finrank_sectionSpace U D
  omega

end GroupOptimization.GeneralDeltaIP.Wing.Cost

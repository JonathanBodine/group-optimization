import GeneralDeltaIP.BlockGood.Marker

/-! # Restoring the words of one block

Let K be the pins outside the block that will stay fixed. Clearing
a word preserves these pins. Conversely, two words whose difference
on the block is private can be spliced without disturbing K.
-/

namespace GroupOptimization.GeneralDeltaIP.Block.GoodExpansion

open Binary

variable {ι : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)} {D I K : Set ι}

theorem prepare (hp : Private B D I) (dis : Disjoint D K)
    {x : ι → ZMod 2} (hx : x ∈ center B K) :
    ∃ y ∈ center B (K ∪ (D ∩ I)), (∀ i ∉ D, y i = x i) ∧
      restrictCoords (ZMod 2) D (x - y) ∈ sectionSpace B D := by
  obtain ⟨y,hy,pins,out,diff⟩ := clear hp x hx.1
  refine ⟨y,⟨hy,LinearMap.mem_ker.mpr ?_⟩,out,diff⟩
  funext i
  rcases i.property with hi | hi
  · exact (out i (fun hd ↦ Set.disjoint_left.mp dis hd hi)).trans
      (congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,hi⟩)
  exact pins i hi

theorem splice (dis : Disjoint D K) {x y z : ι → ZMod 2}
    (hy : y ∈ center B (K ∪ (D ∩ I)))
    (diff : restrictCoords (ZMod 2) D (x - y) ∈ sectionSpace B D)
    (inside : ∀ i ∈ D, z i = x i) (outside : ∀ i ∉ D, z i = y i) :
    z ∈ center B K := by
  obtain ⟨s,hs,out,agree⟩ := mem_sectionSpace.mp diff
  have eq : z = s + y := by
    funext i
    by_cases hi : i ∈ D
    · have e : s i = x i - y i := congrFun agree ⟨i,hi⟩
      rw [inside i hi,Pi.add_apply,e,sub_add_cancel]
    have e : s i = 0 := congrFun out ⟨i,hi⟩
    rw [outside i hi,Pi.add_apply,e,zero_add]
  refine ⟨eq.symm ▸ B.add_mem hs hy.1,LinearMap.mem_ker.mpr ?_⟩
  exact funext fun i ↦ (outside i (fun hd ↦ Set.disjoint_left.mp dis hd i.property)).trans
    (congrFun (LinearMap.mem_ker.mp hy.2) ⟨i,Or.inl i.property⟩)

end GroupOptimization.GeneralDeltaIP.Block.GoodExpansion

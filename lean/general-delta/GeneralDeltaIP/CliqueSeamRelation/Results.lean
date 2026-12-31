import GeneralDeltaIP.CliqueSeamRelation.Words

/-! # Elementary readings on the two sides of a pasted relation -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Matrix Binary Function Block
open scoped Classical

namespace Pasting

variable {E T V : Type} [Fintype E] [Fintype T] [Fintype V]
    {I : Set E} {X : Space E} {H : Relations.Rel E T} {p : T → T}
    {a c : Bits E → T ⊕ V} {y : Bits E}

private theorem split (ext : Pair.Supported X Iᶜ)
    (elem : Pair.Elementary (insideWords (rows I X a c H p)) y) :
    Pair.Elementary (center (insideWords H) Iᶜ) y ∨ Pair.Elementary X y := by
  obtain ⟨inside,outside⟩ := parts ext elem.1
  rw [words ext] at elem
  by_cases zero : I.indicator y = 0
  · have eq : Iᶜ.indicator y = y := by
      funext i
      by_cases hi : i ∈ I
      · have off := congrFun zero i
        rw [Set.indicator_of_mem hi] at off
        exact (Set.indicator_of_notMem (show i ∉ Iᶜ from fun h ↦ h hi) _).trans off.symm
      exact Set.indicator_of_mem hi _
    rw [eq] at outside
    exact .inr ⟨outside,elem.2.1,fun z hz ↦ elem.2.2 z (Submodule.mem_sup_right hz)⟩
  have sub : support (I.indicator y) ⊆ support y := by
    intro i h zero
    by_cases hi : i ∈ I
    · exact h ((Set.indicator_of_mem hi y).trans zero)
    exact h (Set.indicator_of_notMem hi y)
  have back := elem.2.2 _ (Submodule.mem_sup_left inside) zero sub
  rw [bits_equal (Set.Subset.antisymm sub back)] at inside
  exact .inl ⟨inside,elem.2.1,fun z hz ↦ elem.2.2 z (Submodule.mem_sup_left hz)⟩

theorem simple (ext : Pair.Supported X Iᶜ) (key : Keyed H p) :
    SimpleWords (rows I X a c H p) := by
  intro y elem
  rcases split ext elem with inside|outside
  · obtain ⟨i,j,eval⟩ := key.2 y (Generation.unpin inside)
    refine ⟨.inl (p i),.inl (p j),?_⟩
    rintro w ⟨z,hz,s,m,_⟩
    rw [← dot_eq (Pair.mem_onSet.mp inside.1).2 s,eval z hz,m,m]
  refine ⟨Sum.map p id (a y),Sum.map p id (c y),?_⟩
  rintro w ⟨_,_,_,_,check⟩
  exact check _ outside

end Pasting

theorem seamRelation : SeamRelation := by
  intro E T V _ _ _ U I X a c B H p seam sub key
  exact ⟨Pasting.rows I X a c H p,Pasting.projection key I X a c,
    Pasting.free seam sub key,Pasting.words seam.exterior,Pasting.simple seam.exterior key⟩

end GroupOptimization.GeneralDeltaIP.Clique

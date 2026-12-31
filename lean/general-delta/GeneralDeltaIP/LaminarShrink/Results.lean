import GeneralDeltaChallenges.LaminarCollapse

/-! # Merging two compatible parts -/

namespace GroupOptimization.GeneralDeltaIP.Laminar

open scoped Classical

/-- The untouched parts remain compatible because they are disjoint
from the region on which entries may have changed. -/
theorem shrink_eq : Shrink := by
  intro I J _ _ f g P A B dis init ha hb ne fixed good
  have pair : ({A,B} : Set (Set I)) ⊆ P :=
    Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)
  have apart (C) (hc : C ∈ P \ {A,B}) : Disjoint (A ∪ B) C := by
    have ac : A ≠ C := fun eq ↦ hc.2 (.inl eq.symm)
    have bc : B ≠ C := fun eq ↦ hc.2 (.inr eq.symm)
    exact Set.disjoint_union_left.mpr ⟨dis ha hc.1 ac,dis hb hc.1 bc⟩
  unfold shrink
  refine ⟨?_,?_,?_,?_⟩
  · rintro C (rfl|hc) D (rfl|hd) diff
    · exact (diff rfl).elim
    · exact apart _ hd
    · exact (apart _ hc).symm
    exact dis hc.1 hd.1 diff
  · have count := Set.ncard_sdiff_add_ncard_of_subset pair
    rw [Set.ncard_pair ne] at count
    exact (Set.ncard_insert_le _ _).trans_lt (by omega)
  · rw [Set.sUnion_insert]
    ext x
    constructor
    · rintro ((xa|xb)|⟨C,hc,xc⟩)
      · exact Set.mem_sUnion.mpr ⟨A,ha,xa⟩
      · exact Set.mem_sUnion.mpr ⟨B,hb,xb⟩
      exact Set.mem_sUnion.mpr ⟨C,hc.1,xc⟩
    rintro ⟨C,hc,xc⟩
    by_cases hit : C ∈ ({A,B} : Set (Set I))
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hit
      rcases hit with rfl|rfl
      · exact .inl (.inl xc)
      exact .inl (.inr xc)
    exact .inr (Set.mem_sUnion.mpr ⟨C,⟨hc,hit⟩,xc⟩)
  rintro C (rfl|hc)
  · exact good
  intro i hi j hj full
  apply init C hc.1 i hi j hj
  intro a b
  obtain ⟨x,hx,ia,jb⟩ := full a b
  have out : x ∉ A ∪ B := fun h ↦ Set.disjoint_left.mp (apart C hc) h hx
  exact ⟨x,hx,(fixed i x out).symm.trans ia,(fixed j x out).symm.trans jb⟩

end GroupOptimization.GeneralDeltaIP.Laminar

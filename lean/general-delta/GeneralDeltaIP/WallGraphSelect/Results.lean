import GeneralDeltaChallenges.WallGraphFlat

/-! # Selecting a region inside the retained edges -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

theorem select : Select := by
  intro Q M V _ _ a b X F D A P h r zone carries size dis
  obtain ⟨K,inst,j,inj,ends,inside,geometry⟩ := carries
  have mem (k : K) : j k ∈ F := by
    by_contra out
    rcases (ends k).1 with left | right
    · exact Set.disjoint_left.mp dis left (.inl ⟨_,out,rfl⟩)
    exact Set.disjoint_left.mp dis right (.inr ⟨_,out,rfl⟩)
  let l : K → F := fun k ↦ ⟨j k,mem k⟩
  refine ⟨K,V,inst,inferInstance,a,b,l,A,P,D,rfl,?_,size,geometry⟩
  exact ⟨fun _ _ eq ↦ inj (congrArg Subtype.val eq),zone.clear,zone.boundary,
    fun k ↦ (ends k).2.1,fun k ↦ (ends k).2.2,inside⟩

end GroupOptimization.GeneralDeltaIP.WallGraph

import GeneralDeltaChallenges.WallGraphCopy

/-! # Transporting wall drawings along a copy of an induced graph -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Interior Subdivision Function

theorem copyWall_of_ends (ends : EndsInside) : CopyWall := by
  intro M V K U a b A c d B i j copy h large W
  have inside (v) : W.nodes v ∈ A := by
    rcases ends a b _ h W large (Set.mem_range_self v) with
      ⟨e,he,eq⟩ | ⟨e,he,eq⟩
    · exact eq ▸ he.1
    exact eq ▸ he.2
  choose k sub back using fun e ↦ copy.covered (W.steps e) (W.sub e)
  have vertices : Injective (i ∘ W.nodes) :=
    fun u v eq ↦ W.vertices (copy.bij.injOn (inside u) (inside v) eq)
  have edges : Injective k := by
    intro e f eq
    exact W.edges ((back e).symm.trans ((congrArg j eq).trans (back f)))
  refine ⟨⟨W.d,i ∘ W.nodes,k,vertices,edges,sub,?_⟩,?_,?_⟩
  · intro e
    unfold join
    rw [copy.left _ (sub e),copy.right _ (sub e),back]
    rcases W.reads e with ⟨l,r⟩ | ⟨l,r⟩
    · exact .inl ⟨congrArg i l,congrArg i r⟩
    exact .inr ⟨congrArg i l,congrArg i r⟩
  · exact (Set.image_image i W.nodes (rim W.d)).symm
  intro n w
  constructor
  · rintro ⟨v,corner,eq⟩
    exact ⟨_,⟨v,corner,rfl⟩,eq⟩
  rintro ⟨_,⟨v,corner,rfl⟩,rfl⟩
  exact ⟨v,corner,rfl⟩

end GroupOptimization.GeneralDeltaIP.WallGraph

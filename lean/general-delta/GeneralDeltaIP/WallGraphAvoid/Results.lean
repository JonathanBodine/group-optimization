import GeneralDeltaChallenges.WallGraphZone

/-! # A zone missing a separating band stays on its inner side -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

private theorem vertices_mono {M V : Type} {a b : M → V} {X Y : Set M} (sub : X ⊆ Y) :
    vertices a b X ⊆ vertices a b Y :=
  Set.union_subset_union (Set.image_mono sub) (Set.image_mono sub)

theorem avoid_of_crossing (cross : Crossing) : Avoid := by
  rintro M V a b X B J D A P live whole zone ⟨I,O,dis,eq,inner,outer,split⟩ miss
  have cut := cross a b I O B live whole dis eq split
  have away {v} (hv : v ∈ A) (ho : v ∈ vertices a b O) : v ∉ vertices a b I :=
    fun hi ↦ Set.disjoint_left.mp miss hv (cut ⟨hi,ho⟩)
  have inside : A ⊆ vertices a b I := by
    apply zone.tied _ (zone.onDisk.trans (vertices_mono inner))
    intro e ha hb
    have side : e ∈ I ∪ O := by
      rw [eq]
      exact fun h ↦ Set.disjoint_left.mp miss ha (.inl ⟨e,h,rfl⟩)
    rcases side with h | h
    · exact ⟨fun _ ↦ .inr ⟨e,h,rfl⟩,fun _ ↦ .inl ⟨e,h,rfl⟩⟩
    exact iff_of_false (away ha (.inl ⟨e,h,rfl⟩)) (away hb (.inr ⟨e,h,rfl⟩))
  exact Set.disjoint_left.mpr fun _ hv hj ↦ away hv (vertices_mono outer hj) (inside hv)

end GroupOptimization.GeneralDeltaIP.WallGraph

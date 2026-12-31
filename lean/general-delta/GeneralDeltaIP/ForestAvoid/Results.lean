import GeneralDeltaChallenges.ForestPaths

/-! # Stopping before the first forbidden edge on a forest path -/

namespace GroupOptimization.GeneralDeltaIP.ForestLift

private theorem common {V : Type} {T : Tree V} {x y t s : V}
    (ht : t ∈ T.arm x y) (sx : s ∈ T.P x) (sy : s ∈ T.P y) :
    s ∈ T.P t \ {t} := by
  have lt : T.ht s < T.ht t := by
    by_contra! le
    exact ht.2 (T.nested sy (T.chain ht.1 sx le))
  exact ⟨T.chain sx ht.1 lt.le,fun eq ↦ lt.ne (congrArg T.ht eq)⟩

theorem avoid : Avoid := by
  intro V T H D x y left right
  rcases left with empty | ⟨⟨t,⟨ht,_⟩,mem,deep⟩,_⟩
  · have clear {s} (hs : s ∈ T.arm x y) (sd : s ∈ D) : False :=
      Set.notMem_empty s (empty ▸ (show s ∈ T.arm x y ∩ D from ⟨hs,sd⟩))
    rcases right with empty' | ⟨_,⟨t,⟨ht,_⟩,mem,shallow⟩⟩
    · have dis : Disjoint (T.path x y) D := by
        apply Set.disjoint_left.mpr
        rintro s (hs|hs) sd
        · exact clear hs sd
        exact Set.notMem_empty s (empty' ▸ (show s ∈ T.arm y x ∩ D from ⟨hs,sd⟩))
      by_cases hit : ∃ z ∈ H, T.between x y z
      · obtain ⟨z,hz,sub⟩ := hit
        exact Or.inr ⟨z,hz,sub,dis.mono_left sub⟩
      exact Or.inl ⟨fun z hz h ↦ hit ⟨z,hz,h⟩,dis⟩
    have first : T.arm x (T.up t) ⊆ T.arm x y := by
      rintro s ⟨sx,off⟩
      rw [T.prev] at off
      exact ⟨sx,fun sy ↦ off (common ht sy sx)⟩
    have second : T.arm (T.up t) x ⊆ T.arm y x := by
      rintro s ⟨st,off⟩
      rw [T.prev] at st
      exact ⟨T.nested ht.1 st.1,off⟩
    refine Or.inr ⟨T.up t,mem,Set.union_subset_union first second,Set.disjoint_left.mpr ?_⟩
    rintro s (hs|hs) sd
    · exact clear (first hs) sd
    have st := hs.1
    rw [T.prev] at st
    exact (T.depth st.1 st.2).not_ge (shallow s ⟨second hs,sd⟩)
  have first : T.arm x t ⊆ T.arm x y := by
    rintro s ⟨sx,off⟩
    exact ⟨sx,fun sy ↦ off (common ht sx sy).1⟩
  have sub : T.path x t ⊆ T.arm x y := by
    rintro s (hs|hs)
    · exact first hs
    exact (hs.2 (T.nested ht.1 hs.1)).elim
  refine Or.inr ⟨t,mem,sub.trans Set.subset_union_left,Set.disjoint_left.mpr ?_⟩
  rintro s (hs|hs) sd
  · exact hs.2 (T.chain hs.1 ht.1 (deep s ⟨first hs,sd⟩))
  exact hs.2 (T.nested ht.1 hs.1)

end GroupOptimization.GeneralDeltaIP.ForestLift

import GeneralDeltaChallenges.WallGraphDivide
import GeneralDeltaIP.WallGraphSector.Results

/-! # Confining a compass by its bridge attachments -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

theorem confine : Confine := by
  intro M V a b X h g W R D ground _ stays divides
  let K : Set V := core R ∪ {u | ∃ S ⊆ offWall W D, Tied a b Set.univ S ∧
    u ∈ S ∧ ∃ x ∈ core R, linkedTo a b S x}
  have bound : room R D ⊆ K := by
    apply ground.comp.least K Set.subset_union_left
    intro u hu v hv edge
    have clear : v ∉ D := fun mem ↦ hv (.inl mem)
    have interior : v ∉ outline R := fun mem ↦ hv (.inr mem)
    by_cases wall : v ∈ Set.range W.nodes
    · refine Or.inl ⟨?_, interior⟩
      rcases hu with hu | ⟨S, off, tied, mem, x, hx, link⟩
      · obtain ⟨e, _, join⟩ := edge
        by_cases used : e ∈ Set.range W.steps
        · rcases join with ⟨l, r⟩ | ⟨l, r⟩
          · exact r ▸ (stays e used (.inl (l.symm ▸ hu))).2
          exact l ▸ (stays e used (.inr (r.symm ▸ hu))).1
        exact divides u hu v ⟨wall, clear⟩ (.inl ⟨e, used, join⟩)
      exact divides x hx v ⟨wall, clear⟩ (.inr ⟨S, off, tied, link, u, mem, edge.flip⟩)
    have outside : v ∈ offWall W D := fun mem ↦ mem.elim wall clear
    right
    rcases hu with hu | ⟨S, off, tied, mem, x, hx, y, hy, link⟩
    · have single : Tied a b Set.univ {v} := by
        intro w _ i hi j hj
        rw [Set.mem_singleton_iff.mp hi, Set.mem_singleton_iff.mp hj]
      exact ⟨{v}, Set.singleton_subset_iff.mpr outside, single, rfl, u, hu, v, rfl, edge⟩
    exact ⟨insert v S, Set.insert_subset outside off, tied.adjoin mem edge,
      Set.mem_insert _ _, x, hx, y, Or.inr hy, link⟩
  rintro v ⟨rim | inside, wall⟩
  · exact Set.image_subset_range _ _ rim
  rcases bound inside with hv | ⟨S, off, _, mem, _⟩
  · exact hv.1
  exact (off mem (Or.inl wall)).elim

end GroupOptimization.GeneralDeltaIP.WallGraph

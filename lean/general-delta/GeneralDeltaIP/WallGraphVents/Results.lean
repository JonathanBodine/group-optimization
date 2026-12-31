import GeneralDeltaChallenges.WallGraphVents
import GeneralDeltaIP.WallGraphSector.Results

/-! # Off-wall portions of confined compasses -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

theorem vents_disjoint {M V : Type} {a b : M → V} {X : Set M} {h : ℕ}
    (W : Drawing a b X h) (D B : Set V) :
    Disjoint (vents W D B) (Set.range W.nodes) := by
  apply Set.disjoint_left.mpr
  rintro v ⟨S, off, _, mem, _⟩ wall
  exact off mem (.inl wall)

theorem ventYard : VentYard := by
  intro M V a b X h g W R D ground confined
  rintro v (rim | inside)
  · exact .inl (Set.image_subset_range _ _ rim)
  obtain ⟨_, _, _, ⟨x, _, core⟩, _⟩ := show v ∈ room R D from inside
  refine ground.comp.tied.closed (Set.range R.nodes ∪ vents W D (Set.range R.nodes))
    (ground.comp.contains core) (.inl core.1) ?_ inside
  intro u _ fromU y hy edge
  by_cases wall : y ∈ Set.range W.nodes
  · exact .inl (confined ⟨.inr hy, wall⟩)
  have outside : y ∈ offWall W D := by
    rintro (onWall | deleted)
    · exact wall onWall
    exact ground.comp.within hy (.inl deleted)
  right
  rcases fromU with onR | ⟨S, off, tied, mem, z, hz, w, hw, link⟩
  · have single : Tied a b Set.univ {y} := by
      intro f _ i hi j hj
      rw [Set.mem_singleton_iff.mp hi, Set.mem_singleton_iff.mp hj]
    exact ⟨{y}, Set.singleton_subset_iff.mpr outside, single, rfl, u, onR, y, rfl, edge⟩
  exact ⟨insert y S, Set.insert_subset outside off, tied.adjoin mem edge,
    Set.mem_insert _ _, z, hz, w, .inr hw, link⟩

theorem ventGap : VentGap := by
  intro M V a b X h W B D S T d safe sb tb sw tw gap
  apply Set.disjoint_left.mpr
  rintro v ⟨P, pOff, pTied, vp, u, us, j, jp, uj⟩ ⟨Q, qOff, qTied, vq, w, wt, k, kq, wk⟩
  obtain ⟨x, rfl⟩ := sw us
  obtain ⟨y, rfl⟩ := tw wt
  apply gap x y us wt
  apply safe.2 x (sb us) y (Set.disjoint_left.mp safe.1 (tb wt))
  exact .inr ⟨P ∪ Q, Set.union_subset pOff qOff, pTied.merge qTied ⟨v, vp, vq⟩,
    ⟨j, .inl jp, uj⟩, ⟨k, .inr kq, wk⟩⟩

end GroupOptimization.GeneralDeltaIP.WallGraph

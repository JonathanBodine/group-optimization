import GeneralDeltaChallenges.RuralTheta
import GeneralDeltaIP.WallGraphSector.Results

/-! # Pairing the three marked branches of a theta with one additional vertex -/

namespace GroupOptimization.GeneralDeltaIP.Rural

open WallGraph

theorem three : Three := by
  intro E V _ a b H q R th
  have inBody (i side) : R i side ⊆ body q R :=
    fun _ h ↦ .inr ⟨i,side,h⟩
  have incl (i side) : insert (q i) (R i side) ⊆ body q R :=
    Set.insert_subset (.inl (Set.mem_range_self i)) (inBody i side)
  constructor
  · obtain ⟨x,hx,_⟩ := th.meet 0 0 false
    have out : x ∉ Set.range q := by
      rintro ⟨j,rfl⟩
      exact th.avoid _ _ j hx
    have le := Set.ncard_le_ncard (show insert x (Set.range q) ⊆ body q R from
      Set.insert_subset (inBody _ _ hx) Set.subset_union_left)
    rw [Set.ncard_insert_of_notMem out,Set.ncard_range_of_injective th.inj,Nat.card_fin] at le
    exact le
  rintro x ⟨hit,off⟩ i j k ij ik _
  obtain ⟨l,side,hl⟩ := hit.resolve_left off
  have apart (u v) : Disjoint (R u side) (R v (!side)) := by
    cases side
    · exact th.dis u v
    exact (th.dis v u).symm
  have sep (v) (ne : i ≠ v) :
      Disjoint (R l side ∪ insert (q i) (R i side)) (insert (q v) (R v (!side))) := by
    apply Set.disjoint_left.mpr
    rintro z (hz|rfl|hz) (eq|h)
    · exact th.avoid _ _ v (eq ▸ hz)
    · exact Set.disjoint_left.mp (apart _ _) hz h
    · exact ne (th.inj eq)
    · exact th.avoid _ _ _ h
    · exact th.avoid _ _ v (eq ▸ hz)
    exact Set.disjoint_left.mp (apart _ _) hz h
  obtain ⟨s,sl,si⟩ := th.meet l i side
  obtain ⟨t,tj,tk⟩ := th.meet j k (!side)
  refine ⟨_,Set.union_subset (inBody l side) (incl i side),
    _,Set.union_subset (incl j (!side)) (incl k (!side)),
    (th.connected l side).1.merge (th.connected i side).2 ⟨s,sl,.inr si⟩,
    (th.connected j (!side)).2.merge (th.connected k (!side)).2 ⟨t,.inr tj,.inr tk⟩,
    Set.disjoint_union_right.mpr ⟨sep j ij,sep k ik⟩,.inl hl,.inr (.inl rfl),
    .inl (.inl rfl),.inr (.inl rfl)⟩

end GroupOptimization.GeneralDeltaIP.Rural

import GeneralDeltaIP.PlainReturn.Walk
import GeneralDeltaIP.RobustMarks.Remove
import GeneralDeltaIP.CriticalLift.Packing

/-! # Packing the segment returns

The exterior graph prevents arrivals at original readings and
departures at their mates. A return can therefore meet a segment
only at its own chosen terminals. The unions of the paired supports
give disjoint negative sets.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset PlainReturn
open scoped Classical

variable {V : Type} {D : Digraph (State V)} {W S : Finset (State V)} {M : List (State V)}

private theorem contact (route : RegularPath (exterior D W) S M)
    {x y : State V} (hx : x ∈ M) (hy : y ∈ W) (same : y.1 = x.1) : y ∈ S := by
  obtain ⟨chain, _, ne, first, last⟩ := route
  rcases mate_cases same with rfl | rfl
  · exact chain.induction (fun v ↦ v ∈ W → v ∈ S) M
      (fun _ _ e _ m ↦ (e.2.2 m).elim) (fun _ _ ↦ first) _ hx hy
  have rev : M.reverse.IsChain (fun v w ↦ (exterior D W).Adj w v) :=
    List.isChain_reverse.mpr chain
  exact rev.induction (fun v ↦ mate v ∈ W → mate v ∈ S) M.reverse
    (fun _ _ e _ m ↦ (e.2.1 m).elim) (fun _ _ ↦ by rwa [List.head_reverse])
    _ (List.mem_reverse.mpr hx) hy

private theorem off_segment {t : ℕ} {L : Fin t → List (State V)} {i j : Fin t}
    (route : RegularPath (exterior D (forward L)) S M) (onPath : S ⊆ (L i).toFinset)
    (apart : Disjoint (used (L i)) (used (L j))) : Disjoint (used M) (used (L j)) := by
  apply disjoint_left.mpr
  intro v hv hj
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  obtain ⟨y, hy, same⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
  have mem : y ∈ forward L := mem_biUnion.mpr ⟨j, mem_univ _, List.mem_toFinset.mpr hy⟩
  have hi : y ∈ L i := List.mem_toFinset.mp (onPath (contact route hx mem same))
  exact disjoint_left.mp apart (on_used hi) (on_used hy)

theorem plainReturn : PlainReturn := by
  intro I V _ f R p t L paths pack S sub samples
  obtain ⟨M, route, dis⟩ := samples
  apply negative_limit pack t (fun i ↦ used (L i) ∪ used (M i))
  · intro i
    exact negative (paths.1 i).1 (paths.1 i).2.1 (sub i) (route i)
  intro i j ne
  have cross := off_segment (route i) (sub i) (paths.2 ne)
  have back := off_segment (route j) (sub j) (paths.2 ne.symm)
  exact disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨paths.2 ne, back.symm⟩, disjoint_union_right.mpr ⟨cross, dis ne⟩⟩

end GroupOptimization.GeneralDeltaIP.Flow

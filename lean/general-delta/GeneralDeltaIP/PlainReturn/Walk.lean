import GeneralDeltaChallenges.Segments
import GeneralDeltaIP.CriticalLift.Sites

/-! # Returning to a segment in the opposite reading

The lift forgets the direction of the segment. From the last
state of the return we may retrace it to the first, then follow
the segment in either direction to the mate of that last state.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.PlainReturn

open Finset
open scoped Classical

variable {I V : Type} {f : I → Dart V} {R : Finset V} {S W : Finset (State V)}
  {L M : List (State V)}

theorem on_used {x : State V} (m : x ∈ L) : x.1 ∈ used L :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, m, rfl⟩)

private theorem from_head (ne : L ≠ []) (chain : L.IsChain (directed f).Adj)
    (sub : used L ⊆ R) :
    ∀ x ∈ L, ∃ k, (lift (Set.range f)).Walk (both R) k (L.head ne) x := by
  let G := lift (Set.range f)
  have mem (v) (hv : v ∈ L) : v ∈ both R := in_both.mpr (sub (on_used hv))
  have ch : L.IsChain (fun u v ↦ G.adj u v ∧ v ∈ both R) :=
    chain.imp_of_mem_imp fun _ v _ hv e ↦ ⟨lift_edge e, mem v hv⟩
  apply ch.induction (fun v ↦ ∃ k, G.Walk (both R) k (L.head ne) v) L
  · rintro u v ⟨e, hv⟩ ⟨k, path⟩
    exact ⟨k+1, path.trans (.step path.right e (.here hv))⟩
  exact fun _ ↦ ⟨0, .here (mem _ (List.head_mem ne))⟩

theorem negative (ne : L ≠ []) (chain : L.IsChain (inside f R).Adj)
    (sub : S ⊆ L.toFinset) (route : RegularPath (exterior (inside f R) W) S M) :
    Negative f (used L ∪ used M) := by
  obtain ⟨arc, _, hm, first, last⟩ := route
  have seg := from_head (f := f) (R := used L ∪ used M) ne
    (chain.imp fun _ _ e ↦ e.2.2) subset_union_left
  obtain ⟨a, out⟩ := seg _ (List.mem_toFinset.mp (sub first))
  obtain ⟨b, back⟩ := seg _ (List.mem_toFinset.mp (sub last))
  obtain ⟨c, ret⟩ := from_head (f := f) (R := used L ∪ used M) hm
    (arc.imp fun _ _ e ↦ e.1.2.2) subset_union_right _ (List.getLast_mem hm)
  exact ⟨c+a+b, M.getLast hm, mate_distinct _, _, le_rfl,
    (ret.symm.trans out.symm).trans back⟩

end GroupOptimization.GeneralDeltaIP.Flow.PlainReturn

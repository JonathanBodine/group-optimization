import GeneralDeltaIP.Center.Paths
import GeneralDeltaIP.CriticalLift.Reverse

/-! # Containment, uniqueness and path closure of a center

A center contains every other center supported in its region.
Adding a chain between its vertices gives another live strong set in
the region, so the covering property forces the chain to stay inside.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.Center

open Finset
open scoped Classical

variable {V I : Type} {f : I → Dart V} {S T : Finset (State V)} {R H : Finset V}

theorem contains (C : Center f R S) (B : Center f H T) (avoid : sites T ⊆ R) : T ⊆ S :=
  C.covers T avoid B.strong B.live

theorem unique (C : Center f R S) (D : Center f R T) : S = T :=
  Subset.antisymm (D.contains C C.sub) (C.contains D D.sub)

theorem between (C : Center f R S) (L : List (State V)) (chain : L.IsChain (directed f).Adj)
    (ne : L ≠ []) (live : ∀ x ∈ L, x.1 ∈ R) (first : L.head ne ∈ S) (last : L.getLast ne ∈ S) :
    ∀ x ∈ L, x ∈ S := by
  obtain ⟨strong, active⟩ := add_chain C.strong C.live chain ne first last
  have sub : sites (S ∪ L.toFinset) ⊆ R := by
    apply sites_sub.mpr
    apply union_subset (sites_sub.mp C.sub)
    exact fun x hx ↦ in_both.mpr (live x (List.mem_toFinset.mp hx))
  exact fun x hx ↦ C.covers _ sub strong active (mem_union_right _ (List.mem_toFinset.mpr hx))

end GroupOptimization.GeneralDeltaIP.Flow.Center

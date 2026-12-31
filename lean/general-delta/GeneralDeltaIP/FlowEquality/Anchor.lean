import GeneralDeltaChallenges.FlowEqualityFence
import GeneralDeltaIP.FlowEquality.Hubs
import GeneralDeltaIP.MarkedLinks.Reduction
import GeneralDeltaIP.ForcedBoard.Results

/-! # Path closure for the persistent hub -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap DirectedPaths LinkageWall FenceClosure
open scoped Classical

namespace Equality.Hub

open private reverse_edge from GeneralDeltaIP.CriticalLift.Reverse

variable {V I : Type} {f : I → Dart V} {S T : Finset (State V)} {R H : Finset V}

theorem contains (C : Hub f R S) (B : Hub f H T) (avoid : sites T ⊆ R) : T ⊆ S :=
  C.cover T avoid B.strong B.stable

theorem between (C : Hub f R S) (L : List (State V)) (chain : L.IsChain (directed f).Adj)
    (ne : L ≠ []) (live : ∀ x ∈ L, x.1 ∈ R) (first : L.head ne ∈ S) (last : L.getLast ne ∈ S) :
    ∀ x ∈ L, x ∈ S := by
  let A := S ∪ L.toFinset
  obtain ⟨strong,active⟩ := Center.add_chain C.strong (stable_live C.strong C.stable)
    chain ne first last
  have sub : sites A ⊆ R := sites_sub.mpr (union_subset (sites_sub.mp C.sub)
    (fun x hx ↦ in_both.mpr (live x (List.mem_toFinset.mp hx))))
  have chain' : (L.reverse.map mate).IsChain (directed f).Adj := by
    rw [List.isChain_map,List.isChain_reverse]
    exact chain.imp_of_mem_imp fun _ _ _ _ e ↦ reverse_edge e
  have joined := (Center.add_chain strong active chain' (by simp [ne])
    (by rw [List.head_map,List.head_reverse]; exact mem_union_left _ (C.stable _ last))
    (by rw [List.getLast_map,List.getLast_reverse]; exact mem_union_left _ (C.stable _ first))).1
  have eq : A ∪ A.image mate = A ∪ (L.reverse.map mate).toFinset := by
    simp only [A, image_union]
    rw [← union_assoc,union_eq_left.mpr (show S.image mate ⊆ S ∪ L.toFinset from
      image_subset_iff.mpr fun x hx ↦ mem_union_left _ (C.stable x hx))]
    ext
    simp
  have bound : A ∪ A.image mate ⊆ S := by
    refine C.cover _ (sites_sub.mpr (union_subset (sites_sub.mp sub)
      (sites_sub.mp (by rwa [Critical.sites_reverse]))))
      (eq.symm ▸ joined) ?_
    intro x h
    rcases mem_union.mp h with hx | hx
    · exact mem_union_right _ (mem_image_of_mem mate hx)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [mate_twice]
    exact mem_union_left _ hy
  exact fun x hx ↦ bound (mem_union_left _ (mem_union_right _ (List.mem_toFinset.mpr hx)))

end Equality.Hub

end GroupOptimization.GeneralDeltaIP.Flow

import GeneralDeltaChallenges.WallGraphExterior
import GeneralDeltaIP.WallGraphSector.Results

/-! # Locality of bridge attachments behind an exterior separator -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Tracks
open scoped Classical

/-- Retain the first endpoint and all off-wall vertices, with one final
adjacency to the other endpoint. This includes the single-edge case. -/
private theorem approach {M V : Type} {a b : M → V} {X : Set M} {h : ℕ}
    {W : Drawing a b X h} {D : Set V} {u v : V} (link : bridge W D u v) :
    ∃ L ⊆ insert u (offWall W D), u ∈ L ∧ Tied a b Set.univ L ∧ linkedTo a b L v := by
  rcases link with ⟨e, _, edge⟩ | ⟨S, sub, tied, ⟨x, hx, first⟩, y, hy, last⟩
  · refine ⟨{u}, Set.singleton_subset_iff.mpr (Set.mem_insert _ _), rfl, ?_,
      u, rfl, e, Set.mem_univ _, edge.symm⟩
    intro w _ x hx y hy
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
  exact ⟨insert u S, Set.insert_subset_insert sub, Set.mem_insert _ _,
    tied.adjoin hx first.flip, y, Or.inr hy, last⟩

/-- The separator keeps the bridge away from the exterior, so a distant
attachment would extend the reserve. -/
theorem sealPatch : Seal := by
  intro M V a b X h W p C t g B D K allow _ dis block
  refine ⟨dis, ?_⟩
  intro x hx y hy link
  obtain ⟨L, sub, start, tied, endpt, he, last⟩ := approach link
  have held : L ⊆ K := by
    apply tied.closed K start (block.start hx)
    intro u _ hu v hv adj
    rcases sub hv with rfl | off
    · exact block.start hx
    apply block.carry u hu v _ adj
    refine ⟨?_, fun mem ↦ off (Or.inr mem)⟩
    by_cases mem : v ∈ exterior W C t g
    · exact Or.inr mem
    exact Or.inl (fun hit ↦ hit.elim (fun h ↦ off (Or.inl h)) mem)
  have away : W.nodes y ∉ exterior W C t g := by
    intro hit
    exact Set.disjoint_left.mp block.miss
      (block.carry endpt (held he) _ ⟨Or.inr hit, hy⟩ last.flip) hit
  have miss : Disjoint (insert (W.nodes y) L) (exterior W C t g) := by
    apply Set.disjoint_left.mpr
    rintro v (rfl | hv)
    · exact away
    exact Set.disjoint_left.mp block.miss (held hv)
  refine C.maximal x y (allow x (fun hit ↦ Set.disjoint_left.mp block.miss
    (held start) (Or.inl hit))) (allow y (fun hit ↦ away (Or.inl hit))) _
    ⟨Or.inr start, Set.mem_insert _ _, tied.adjoin he last.flip, ?_⟩
    (fun i ↦ miss.mono_right (fun _ hv ↦ Or.inr (Set.mem_iUnion.mpr ⟨i, hv⟩)))
  rintro z (eq | hz)
  · exact Or.inr (W.vertices eq)
  rcases sub hz with eq | off
  · exact Or.inl (W.vertices eq)
  exact (off (Or.inl ⟨z, rfl⟩)).elim

end GroupOptimization.GeneralDeltaIP.WallGraph

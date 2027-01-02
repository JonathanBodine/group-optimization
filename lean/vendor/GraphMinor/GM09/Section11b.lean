-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.GM09.Section11a
import GraphMinor.GM09.Section2d
import GraphMinor.GM09.Section3a

/-!
# Graph Minors IX, Section 11 (Part 2): Prominences, Lawns, the Wall, and Parks ((11.1)–(11.5))

This file formalizes (11.1), (11.2), (11.3), (11.4), and (11.5) from Section 11 of
N. Robertson and P. D. Seymour, *Graph Minors. IX. Disjoint crossed paths*,
J. Combin. Theory Ser. B **49** (1990) 40–77 (pages 67–70).
-/

@[expose] public section

namespace GraphMinor.GM09

open Set Topology Graph GraphMinor.Surface GraphMinor.GM06

universe u v w

variable {α : Type u} {β : Type v}

/-! ## Basic topological and drawing lemmas -/

theorem graphDrawingVertexSet_eq_singleton {S : Type w} [TopologicalSpace S]
    {G : Graph α β} (Γ : GraphDrawing G S) {v : α} (hv : v ∈ V(G)) :
    graphDrawingVertexSet Γ v = {(Γ.iso.vertexEquiv ⟨v, hv⟩).1} := by
  ext x
  simp [graphDrawingVertexSet, hv, eq_comm]

theorem graphDrawingVertexSet_inj {S : Type w} [TopologicalSpace S]
    {G : Graph α β} (Γ : GraphDrawing G S) {u v : α} {x : S}
    (hu : x ∈ graphDrawingVertexSet Γ u) (hv : x ∈ graphDrawingVertexSet Γ v) :
    u = v := by
  rcases hu with ⟨huG, rfl⟩
  rcases hv with ⟨hvG, hveq⟩
  have hsub : Γ.iso.vertexEquiv ⟨v, hvG⟩ = Γ.iso.vertexEquiv ⟨u, huG⟩ :=
    Subtype.ext hveq
  exact congrArg Subtype.val (Γ.iso.vertexEquiv.injective hsub).symm

theorem graphDrawingEdgeSet_eq {S : Type w} [TopologicalSpace S]
    {G : Graph α β} (Γ : GraphDrawing G S) {e : β} (he : e ∈ E(G)) :
    graphDrawingEdgeSet Γ e = (Γ.iso.edgeEquiv ⟨e, he⟩).1 := by
  ext x
  simp [graphDrawingEdgeSet, he]

theorem graphDrawingVertexSet_subset_subgraphU_of_mem {S : Type w} [TopologicalSpace S]
    {G P : Graph α β} (Γ : GraphDrawing G S) {v : α} (hv : v ∈ V(P)) :
    graphDrawingVertexSet Γ v ⊆ graphDrawingSubgraphU Γ P :=
  (subset_biUnion_of_mem (u := fun u => graphDrawingVertexSet Γ u) hv).trans subset_union_left

theorem graphDrawingEdgeSet_subset_subgraphU_of_mem {S : Type w} [TopologicalSpace S]
    {G P : Graph α β} (Γ : GraphDrawing G S) {e : β} (he : e ∈ E(P)) :
    graphDrawingEdgeSet Γ e ⊆ graphDrawingSubgraphU Γ P :=
  subset_closure.trans
    ((subset_biUnion_of_mem (u := fun f => closure (graphDrawingEdgeSet Γ f)) he).trans
      subset_union_right)

theorem mem_vertexSet_of_graphDrawingVertexSet_subset_subgraphU {S : Type w} [TopologicalSpace S]
    {G P : Graph α β} (Γ : GraphDrawing G S) (hPG : P ≤ G) {v : α} (hv : v ∈ V(G))
    (hsub : graphDrawingVertexSet Γ v ⊆ graphDrawingSubgraphU Γ P) :
    v ∈ V(P) := by
  let x := (Γ.iso.vertexEquiv ⟨v, hv⟩).1
  have hx_v : x ∈ graphDrawingVertexSet Γ v := ⟨hv, rfl⟩
  have hx_V : x ∈ Γ.drawing.V := (Γ.iso.vertexEquiv ⟨v, hv⟩).2
  rcases hsub hx_v with hx_vert | hx_edge
  · obtain ⟨u, huP, hxu⟩ := mem_iUnion₂.mp hx_vert
    exact (graphDrawingVertexSet_inj Γ hx_v hxu) ▸ huP
  · obtain ⟨e, heP, hxe⟩ := mem_iUnion₂.mp hx_edge
    obtain ⟨a, b, habP⟩ := P.exists_isLink_of_mem_edgeSet heP
    have habG : G.IsLink e a b := habP.mono hPG
    have haG : a ∈ V(G) := habG.left_mem
    have hbG : b ∈ V(G) := habG.right_mem
    have heG : e ∈ E(G) := habG.edge_mem
    rw [graphDrawingEdgeSet_eq Γ heG] at hxe
    have hlink := (Γ.iso.isLink_iff ⟨e, heG⟩ ⟨a, haG⟩ ⟨b, hbG⟩).mp habG
    have hx_inter : x ∈ closure (Γ.iso.edgeEquiv ⟨e, heG⟩).1 ∩ Γ.drawing.V := ⟨hxe, hx_V⟩
    rw [hlink.2.2.2] at hx_inter
    rcases hx_inter with hx_a | hx_b
    · have hva : v = a := graphDrawingVertexSet_inj Γ hx_v ⟨haG, hx_a.symm⟩
      exact hva ▸ habP.left_mem
    · have hvb : v = b := graphDrawingVertexSet_inj Γ hx_v ⟨hbG, Set.mem_singleton_iff.mp hx_b ▸ rfl⟩
      exact hvb ▸ habP.right_mem

/-! ## Regular presentations and parks (Section 11, pages 67–68) -/

/-! ## Helper lemmas on prominences, short paths, and triangles -/

/-! ## Proof of (11.1) and (11.2) -/

/-! ## Triangles and Proof of (11.3) -/

/-! ## Proof of (11.4) -/

/-! ## Outer park neighborhood and Proof of (11.5) -/

end GraphMinor.GM09

-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.GM09.RuralClean
public import GraphMinor.Surface.EdgeLens
public import GraphMinor.Surface.EdgeLoop

/-!
# Adding an edge or a vertex to a rural neighborhood

The proof of (6.1) deletes an edge or a vertex from a counterexample, and uses that the smaller
society has small sophistication. To go back we must add the edge or the vertex to the rural
neighborhood of a composition. Here we do so in the four cases that arise: an edge parallel to an
edge of the neighborhood, a loop at a vertex off the inner disc, an edge joining two consecutive
vertices of `Ω̄`, and a new isolated vertex of `Ω̄`.
-/

@[expose] public section

namespace GraphMinor.GM09

open Set Function Topology Graph GraphMinor GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM11

universe u v

variable {α : Type u} {β : Type v}

/-- The edge of a drawing that represents a link has the two vertices as the ends of its closure. -/
theorem closure_inter_V_of_isLink {G : Graph α β} (Γ : GraphDrawing G EuclideanPlane) {f : β}
    {u w : α} (hl : G.IsLink f u w) :
    graphDrawingEdgeSet Γ f ∈ Γ.drawing.E ∧
      closure (graphDrawingEdgeSet Γ f) ∩ Γ.drawing.V = {vertexPt Γ u, vertexPt Γ w} := by
  have he : f ∈ E(G) := hl.edge_mem
  have hu : u ∈ V(G) := hl.left_mem
  have hw : w ∈ V(G) := hl.right_mem
  have hlink := (Γ.iso.isLink_iff ⟨f, he⟩ ⟨u, hu⟩ ⟨w, hw⟩).mp hl
  rw [graphDrawingEdgeSet_eq Γ he]
  refine ⟨(Γ.iso.edgeEquiv ⟨f, he⟩).2, ?_⟩
  rw [← vertexEquiv_eq_vertexPt Γ ⟨u, hu⟩, ← vertexEquiv_eq_vertexPt Γ ⟨w, hw⟩]
  exact hlink.2.2.2


end GraphMinor.GM09

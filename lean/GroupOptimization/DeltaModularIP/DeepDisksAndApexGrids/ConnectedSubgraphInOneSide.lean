import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.ConnectedSubgraphInOneSideHelpers
import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open scoped Classical Sym2
open Deep
open PlaneWall (Sphere)

variable {α β ι : Type}

open Relation (ReflTransGen)
open Real (pi)
open Topology

-- The component arguments for (D1)–(D3) apply to any subgraph Q. In particular
-- they can be used while tracing the boundary through the trees of a square.
private lemma connectedSubgraphInOneSide_aux_general (R : RuralCompass α β ι)
    (D : Drawing R.nodeGraph) (Q X : Graph α (NodeEdge α ι))
    (hQ : Q ≤ R.nodeGraph) (hX : X ≤ R.nodeGraph)
    (connected : Connected X) (apart : Disjoint X.vertexSet Q.vertexSet) :
    ∃ U, Side (D.image Q) U ∧ D.image X ⊆ U := by
  obtain ⟨x, hx⟩ := connected.1
  have out : D.pos x ∈ (D.image Q)ᶜ := fun h ↦ Set.disjoint_left.mp apart hx
    (GridPathFacts.vertex D hQ (hX.1 hx) h)
  let U := connectedComponentIn (D.image Q)ᶜ (D.pos x)
  have side : Side (D.image Q) U := ⟨_, out, rfl⟩
  have step {e a b} (h : X.IsLink e a b) := connectedSubgraphInOneSide_aux_edge D hQ
    (h.mono hX) (Set.disjoint_left.mp apart h.left_mem) (Set.disjoint_left.mp apart h.right_mem) side
  have verts (y) (hy : y ∈ X.vertexSet) : D.pos y ∈ U := by
    obtain ⟨P, rfl, rfl⟩ := connected.2 x hx y hy
    exact GridPathFacts.along P (fun v ↦ D.pos v ∈ U) (mem_connectedComponentIn out)
      (fun i h ↦ (step (P.follows i) h).2) (Fin.last _)
  refine ⟨U, side, Set.union_subset (Set.image_subset_iff.mpr fun y hy ↦ verts y hy)
    (Set.iUnion_subset fun e ↦ Set.iUnion_subset fun he ↦ ?_)⟩
  obtain ⟨a, b, h⟩ := Graph.exists_isLink_of_mem_edgeSet he
  exact (step h (verts a h.left_mem)).1

/-- Appendix D.8 (D1). In the fixed polygonal drawing of the node graph, a connected
subgraph without vertices on a cycle Q lies in one side of Q. -/
theorem connectedSubgraphInOneSide (R : RuralCompass α β ι)
    (D : Drawing R.nodeGraph) (hD : D.Polygonal) (Q X : Graph α (NodeEdge α ι))
    (hQ : Q ≤ R.nodeGraph) (cycle : IsCycle Q) (hX : X ≤ R.nodeGraph)
    (connected : Connected X) (apart : Disjoint X.vertexSet Q.vertexSet) :
    ∃ U, Side (D.image Q) U ∧ D.image X ⊆ U := by
  exact connectedSubgraphInOneSide_aux_general R D Q X hQ hX connected apart

end GroupOptimization.DeltaModularIP
end

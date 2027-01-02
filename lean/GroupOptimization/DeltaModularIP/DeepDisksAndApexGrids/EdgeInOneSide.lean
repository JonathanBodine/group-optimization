import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.EdgeInOneSideHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open scoped Classical Sym2
open Deep
open PlaneWall (Sphere)

variable {α β ι : Type}

open Relation (ReflTransGen)
open Real (pi)
open Topology

/-- Appendix D.8 (D2). In the fixed polygonal drawing of the node graph, an edge
off the cycle Q has its interior in one side and its ends in that side's closure. -/
theorem edgeInOneSide (R : RuralCompass α β ι) (D : Drawing R.nodeGraph) (hD : D.Polygonal)
    (Q : Graph α (NodeEdge α ι)) (hQ : Q ≤ R.nodeGraph) (cycle : IsCycle Q)
    (e : NodeEdge α ι) (x y : α) (he : R.nodeGraph.IsLink e x y) (off : e ∉ Q.edgeSet) :
    ∃ U, Side (D.image Q) U ∧ D.edge e \ {D.pos x, D.pos y} ⊆ U ∧
      D.pos x ∈ closure U ∧ D.pos y ∈ closure U := by
  exact edgeInOneSide_aux_general R D Q hQ e x y he off

end GroupOptimization.DeltaModularIP
end

import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.PathMeetsCycleHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open scoped Classical Sym2
open Deep
open PlaneWall (Sphere)

variable {α β ι : Type}

open Relation (ReflTransGen)
open Real (pi)
open Topology

/-- Appendix D.8 (D3). In the fixed polygonal drawing of the node graph, a path
between different sides of Q contains a vertex of Q. -/
theorem pathMeetsCycle (R : RuralCompass α β ι) (D : Drawing R.nodeGraph) (hD : D.Polygonal)
    (Q : Graph α (NodeEdge α ι)) (hQ : Q ≤ R.nodeGraph) (cycle : IsCycle Q)
    (P : GraphPath R.nodeGraph) (U W : Set Sphere) (hU : Side (D.image Q) U)
    (hW : Side (D.image Q) W) (hne : U ≠ W) (hx : D.pos P.first ∈ U) (hy : D.pos P.last ∈ W) :
    (P.vertices ∩ Q.vertexSet).Nonempty := by
  exact pathMeetsCycle_aux_general R D Q hQ P U W hU hW hne hx hy

end GroupOptimization.DeltaModularIP
end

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

lemma pathMeetsCycle_aux_general (R : RuralCompass α β ι) (D : Drawing R.nodeGraph)
    (Q : Graph α (NodeEdge α ι)) (hQ : Q ≤ R.nodeGraph)
    (P : GraphPath R.nodeGraph) (U W : Set Sphere) (hU : Side (D.image Q) U)
    (hW : Side (D.image Q) W) (hne : U ≠ W) (hx : D.pos P.first ∈ U) (hy : D.pos P.last ∈ W) :
    (P.vertices ∩ Q.vertexSet).Nonempty := by
  by_contra miss
  have away (i) : P.vertex i ∉ Q.vertexSet := fun h ↦ miss ⟨_, ⟨i, rfl⟩, h⟩
  have hy' : D.pos P.last ∈ U := GridPathFacts.along P (fun v ↦ D.pos v ∈ U) hx
    (fun i h ↦ (connectedSubgraphInOneSide_aux_edge D hQ (P.follows i)
      (away _) (away _) hU h).2) (Fin.last _)
  obtain ⟨a, _, rfl⟩ := hU
  obtain ⟨b, _, rfl⟩ := hW
  exact hne ((connectedComponentIn_eq hy').trans (connectedComponentIn_eq hy).symm)

end GroupOptimization.DeltaModularIP
end

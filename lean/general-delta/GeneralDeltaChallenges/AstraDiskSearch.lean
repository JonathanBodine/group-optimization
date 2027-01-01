import GeneralDeltaChallenges.AstraDiskRural
import GeneralDeltaChallenges.AstraDiskPacking
import GraphMinor.Compute.Specs9
import GraphMinor.Compute.GM13SocietyDivisionRead

/-! # Theorems 8.9 and 8.10. Flat subwalls and rural divisions

We use the multigraph word-RAM encoding of Graph Minors XIII for the
running-time assertions. The structural results below also use the
edge-labelled representations of this paper.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open GraphMinor.Compute

/-- The RAM receives the graph with edge multiplicities and the wall,
including its subdivision paths. The output gives either branch sets
or a deletion set and the requested disjoint subwalls. Flatness and
division are tested in the graph with the original wall restored. -/
def TimedWalls : Prop :=
  ∀ p t h : ℕ, 2 ≤ h → Even h →
    ∃ H : ℕ, p ^ 2 + 2 ≤ H ∧ Even H ∧
      ∃ P : Cmd, ComputesArrRelInTime
        (fun x : Alg97Input H ↦ (x.n + 1) * (x.G.numEdges + x.n + 1))
        encAlg97In (IsAlg97Output p t h H) P id

/-- The society of a flat wall consists of its compass with the four
corners in perimeter order and admits no cross. The stronger algorithm
here allows any boundary order without a cross. Its resource bound
uses the size of this input society alone. The decoded parts retain
the actual loops and parallel edges. -/
def TimedDivision : Prop :=
  ∃ P : Cmd, ComputesRelInTime
    (fun x : GM13SocietyInput ↦ (x.n + 1) * (x.G.numEdges + x.n + 1))
    (fun x s ↦ s.arrs 0 = x.enc ∧
      ¬ GraphMinor.GM13.HasCross (case3MultigraphSociety x.G x.omega x.nodup_omega))
    GM13ActualRuralOutput P id

def WallSearch : Prop := FlatSubwalls ∧ TimedWalls

def DivisionSearch : Prop := TopologicalDivision ∧ TimedDivision

end GroupOptimization.GeneralDeltaIP.Astra.Disk

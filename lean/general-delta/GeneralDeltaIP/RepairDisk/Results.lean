import GeneralDeltaIP.RepairDisk.Basic
import GeneralDeltaIP.RepairCycle.Results
import GeneralDeltaIP.RepairBoundary.Results

/-! # A disk boundary stated in terms of disjoint connected sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem boundaryComponent : BoundaryComponent := boundaryComponent_of_cycle cycleLaws

theorem diskPairs : DiskPairs := diskPairs_of_boundary cycleLaws alternating boundaryComponent

theorem diskJoin : DiskJoin := diskJoin_of_pairs cycleLaws diskPairs

end GroupOptimization.GeneralDeltaIP.PairRepair

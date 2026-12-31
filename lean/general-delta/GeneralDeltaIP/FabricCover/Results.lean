import GeneralDeltaIP.FabricCover.Proofs
import GeneralDeltaIP.FabricCapture.Results
import GeneralDeltaIP.FabricGraphic.Results

/-! # Graphic comparison using a clean center -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fabric

open Finset Matrix Module Function
open Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

theorem cover : Cover := coverOf capture graphic lowCost

end GroupOptimization.GeneralDeltaIP.Fabric

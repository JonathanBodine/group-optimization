import GeneralDeltaIP.RepairBlockCount.Results
import GeneralDeltaIP.RepairDrop.Results
import GeneralDeltaIP.RepairStep.Results
import GeneralDeltaIP.RepairRank.Results

/-! # Decreasing witness rank by opening the blocks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem blockCount : BlockCount := blockCount_of_compare compareReleases

theorem blockStep : BlockStep := blockStep_of_drops blockCount dropTwo

end GroupOptimization.GeneralDeltaIP.PairRepair

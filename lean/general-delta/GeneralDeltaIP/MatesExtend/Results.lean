import GeneralDeltaIP.MatesExtend.Basic
import GeneralDeltaIP.MatesFull.Results
import GeneralDeltaIP.MatesLift.Results

/-! # Extending ordered matchings to both shores -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem extendPairs : Extend := extend_of_order lifting fullOrder

end GroupOptimization.GeneralDeltaIP.Mates

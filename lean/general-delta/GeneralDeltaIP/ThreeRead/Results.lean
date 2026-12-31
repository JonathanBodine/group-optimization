import GeneralDeltaIP.ThreeRead.Lift
import GeneralDeltaIP.ThreeAuto.Results
import GeneralDeltaIP.ThreeCompile.Results
import GeneralDeltaIP.ThreeCompute.Results

/-! # A signed approximation preserving every additive triple -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ThreeRead

open Finset Matrix Module Function
open Binary Cap Saturation Actual Subdivision
open scoped Classical

theorem compute : Compute := computeOf small detect compile

theorem automatic : Auto := autoOf compute

end GroupOptimization.GeneralDeltaIP.ThreeRead

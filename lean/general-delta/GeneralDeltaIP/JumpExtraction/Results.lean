import GeneralDeltaIP.TrackNetSubsets.Results
import GeneralDeltaIP.TrackNetPacking.Results

/-! # A bounded border and sufficiently large width force a repeated jump path -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Jump

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem extraction : Extraction := TrackNet.fromPacking TrackNet.packing

end GroupOptimization.GeneralDeltaIP.Jump

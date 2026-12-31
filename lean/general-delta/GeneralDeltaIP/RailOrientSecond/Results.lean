import GeneralDeltaIP.RailOrientSecond.Basic
import GeneralDeltaIP.RailOrientFirst.Results
import GeneralDeltaIP.RailOrientReverse.Results
import GeneralDeltaIP.RailOrderTracks.Results
import GeneralDeltaIP.RailOrderStrips.Results

/-! # Opposite orientations and separation, using the order on each list -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RailOrder

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem secondaryResult : Secondary := secondaryOf reversed propagate

theorem stripOrder : StripOrder := stripOrderOf trackOrder

end GroupOptimization.GeneralDeltaIP.RailOrder

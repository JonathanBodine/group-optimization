import GroupOptimization.DeltaModularIP.Shared.TrackNet.Packing

/-! # A bounded border and sufficiently large width force a repeated jump path -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Jump

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem extraction : Extraction := TrackNet.fromPacking TrackNet.packing

end GroupOptimization.DeltaModularIP.Shared.Jump

end

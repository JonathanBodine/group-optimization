import GeneralDeltaIP.RailGridBoundary.Results
import GeneralDeltaIP.RailGridDraw.Results
import GeneralDeltaIP.RailGridNetwork.Results

/-! # A simultaneous network of ladders in the face grid -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RailGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem boundary : Boundary := boundaryOf betweenSlots safeInj

theorem draw : Draw := drawOf boundary

theorem networkResult : Network := networkOf draw fill

end GroupOptimization.GeneralDeltaIP.RailGrid

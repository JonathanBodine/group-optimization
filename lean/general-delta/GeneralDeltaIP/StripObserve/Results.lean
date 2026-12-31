import GeneralDeltaIP.StripObserve.Basic
import GeneralDeltaIP.StripClear.Results

/-! # Clearing an arbitrary set of observations from the unique minor bound -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Strip

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem clearObservations : ClearObservations := clearObservations_of_width clearWidth

end GroupOptimization.GeneralDeltaIP.Strip

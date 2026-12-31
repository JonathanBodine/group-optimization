import GeneralDeltaIP.FencesPlace.Basic
import GeneralDeltaIP.FencesPin.Results

/-! # The level alternative for connected separators with spoked grid data -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fences

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem place : Place := place_of pin

end GroupOptimization.GeneralDeltaIP.Fences

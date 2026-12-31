import GeneralDeltaIP.LiftGridRoute.Basic
import GeneralDeltaIP.LiftGridStart.Basic
import GeneralDeltaIP.LiftGridRim.Results

/-! # The last construction needed for the marked array -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.LiftGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem start : Start := start_of rimArray

theorem finish : Finish := finish_of start

end GroupOptimization.GeneralDeltaIP.LiftGrid

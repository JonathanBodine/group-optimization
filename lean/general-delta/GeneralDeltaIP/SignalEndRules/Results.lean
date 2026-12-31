import GeneralDeltaIP.SignalEndRules.Basic
import GeneralDeltaIP.SignalEnds.Results

/-! # Both sides of the path in terminal coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem endRules : EndRules := endRules_of_incidence integrateStep incidence

end GroupOptimization.GeneralDeltaIP.Signal

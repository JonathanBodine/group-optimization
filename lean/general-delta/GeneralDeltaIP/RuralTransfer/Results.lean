import GeneralDeltaIP.RuralBridge.Results
import GeneralDeltaIP.RuralRails.Results
import GeneralDeltaIP.RuralFork.Results

/-! # Converting a blocked exit into the three branches -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem bridge : Bridge := bridgeOf both splitExit firstHit

end GroupOptimization.GeneralDeltaIP.Rural

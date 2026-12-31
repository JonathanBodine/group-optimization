import GeneralDeltaIP.RuralExit.Results
import GeneralDeltaIP.RuralNoCut.Results
import GeneralDeltaIP.RuralTheta.Results

/-! # Four exits obstruct the uncrossed rim -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem augment : Augment := augmentOf noCut

theorem obstruction : Obstruction := obstructionOf augment

end GroupOptimization.GeneralDeltaIP.Rural

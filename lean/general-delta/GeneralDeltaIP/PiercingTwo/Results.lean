import GeneralDeltaIP.PiercingTwo.Basic
import GeneralDeltaIP.PiercingOne.Results

/-! # A common budget for both orders -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Piercing

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem twoOrders : TwoOrders := twoOrders_of_heavy heavy

end GroupOptimization.GeneralDeltaIP.Piercing

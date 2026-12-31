import GeneralDeltaIP.DeviceTouch.Pins
import GeneralDeltaIP.DeviceLayer.Results
import GeneralDeltaIP.DeviceTurns.Results

/-! # Flag loss under disjoint star replacements -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Touch

theorem starFlags : StarFlags := by
  intro E _ U e inj free
  apply flagTransfer U _ (touch e) (Touch.mono e) (Touch.empty e) (full inj)
  intro A B sub reg
  rw [layer_eq inj free]
  exact layer_regular inj free A B sub reg

theorem turnFlags : TurnFlags := turnFlags_of_star starFlags

end GroupOptimization.GeneralDeltaIP.Device

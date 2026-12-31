import GeneralDeltaIP.DeviceSplit.Basic
import GeneralDeltaIP.DeviceColour.Results
import GeneralDeltaIP.DeviceSplitImage.Results
import GeneralDeltaIP.DeviceColourBlocks.Results

/-! # Splitting every two-mark block without changing any readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem splitFrame : SplitFrame := splitFrame_of_parts colourWords splitImage colourBlocks

end GroupOptimization.GeneralDeltaIP.Device

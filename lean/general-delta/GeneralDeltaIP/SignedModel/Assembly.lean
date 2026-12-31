import GeneralDeltaIP.SignedModel.Pin
import GeneralDeltaIP.JointSystem.Results
import GeneralDeltaIP.PinSystem.Results
import GeneralDeltaIP.FaithfulPins.Results

/-! # The signed model has a faithful TU extension -/

namespace GroupOptimization.GeneralDeltaIP.Packing

theorem signedExtension : SignedExtension :=
  extension_of_systems jointSystem faithfulPins pinSystem

end GroupOptimization.GeneralDeltaIP.Packing

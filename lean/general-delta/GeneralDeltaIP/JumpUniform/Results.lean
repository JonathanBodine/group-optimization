import GeneralDeltaIP.JumpUniform.Basic
import GeneralDeltaIP.JumpVisit.Results

/-! # Homogeneous sampling along a return itinerary -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Jump

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem uniformVisits : UniformVisits := uniformVisits_of_rows sampleRows

end GroupOptimization.GeneralDeltaIP.Jump

import GeneralDeltaIP.MatesEndpoint.Basic
import GeneralDeltaIP.MatesEncode.Results
import GeneralDeltaIP.MatesBookWords.Results
import GeneralDeltaIP.MatesCompress.Results

/-! # Admissible paths with bounded matching errors have bounded length -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem endpointBound : EndpointBound := endpointOf noGrowth encode bookWords

end GroupOptimization.GeneralDeltaIP.Mates

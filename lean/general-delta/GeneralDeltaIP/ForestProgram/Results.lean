import GeneralDeltaIP.ForestStitch.Results
import GeneralDeltaIP.ForestViews.Results
import GeneralDeltaIP.ForestStitchCode.Results

/-! # The stitched comparison has the original error bound -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

theorem stitch_ok : Stitch := stitch_of views_ok

end GroupOptimization.GeneralDeltaIP.ForestCode

import GeneralDeltaIP.TimedPaths.Basic
import GeneralDeltaIP.TimedBand.Results
import GeneralDeltaIP.TimedPadding.Results

/-! # From the path bound to the bordered width bound -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Timed

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem fromPaths : FromPaths := fromPaths_of_repeat pad chooseBand readBand readPath

end GroupOptimization.GeneralDeltaIP.Timed

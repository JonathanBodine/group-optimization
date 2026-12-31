import GeneralDeltaIP.Scenery.Results
import GeneralDeltaIP.SceneryDisplay.Results
import GeneralDeltaIP.SceneryDivide.Results

/-! # The interface with the original displayed graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Scenery

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem fromDisplay : FromDisplay := fromDisplayOf totalSpec

theorem splitResult : Split := splitOf viewSpec totalSpec viewInputs

end GroupOptimization.GeneralDeltaIP.Scenery

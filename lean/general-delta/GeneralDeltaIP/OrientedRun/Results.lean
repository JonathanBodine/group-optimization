import GeneralDeltaIP.OrientedBraced.Results
import GeneralDeltaIP.OrientedDetected.Results
import GeneralDeltaIP.OrientedTransfer.Results

/-! # A change in cross readings and comparison of orientations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Oriented

open Finset Function Filter
open scoped Classical

theorem detected : Detected := detectedOf matchTracks

theorem enabled : Enabled := enabledOf matchTracks

theorem transfer : Transfer := transferOf matchTracks enabled

end GroupOptimization.GeneralDeltaIP.Oriented

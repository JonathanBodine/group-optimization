import GeneralDeltaIP.CrossLinks.Basic
import GeneralDeltaIP.CrossOrientation.Results
import GeneralDeltaIP.CrossReach.Results

/-! # Shared orientations along spatial links -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Cross

open Finset Function Filter
open scoped Classical

theorem orientation : Orientation := orientationOf read

theorem links : Links := linksOf read

end GroupOptimization.GeneralDeltaIP.Cross

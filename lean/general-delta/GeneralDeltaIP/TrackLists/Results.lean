import GeneralDeltaIP.TrackLists.Basic
import GeneralDeltaIP.TrackClasses.Results

/-! # The bounded track decomposition before contact refinement -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem rowClasses : RowClasses := rowClasses_of_scores splitScores

theorem tracks : Tracks := tracks_of_classes rowClasses

end GroupOptimization.GeneralDeltaIP.Track

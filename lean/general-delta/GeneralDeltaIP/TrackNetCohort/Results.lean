import GeneralDeltaIP.TrackNetCohort.Basic
import GeneralDeltaIP.TrackNetSpans.Results

/-! # A uniform bound on disjoint detours with a common itinerary -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem crowded : Crowded := crowded_of_across across

theorem sameRoute : SameRoute := sameRoute_of_spans thinSpans crowded

end GroupOptimization.GeneralDeltaIP.TrackNet

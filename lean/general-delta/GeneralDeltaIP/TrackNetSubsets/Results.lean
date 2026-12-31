import GeneralDeltaIP.TrackNetSubsets.Basic
import GeneralDeltaIP.TrackNetGather.Basic
import GeneralDeltaIP.TrackNetCohort.Results

/-! # Packing across all cuts of all track collections -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem gather : Gather := gather_of_same sameRoute

theorem inSubsets : InSubsets := inSubsets_of_gather gather

theorem packing : Packing := packing_of_subsets inSubsets

end GroupOptimization.GeneralDeltaIP.TrackNet

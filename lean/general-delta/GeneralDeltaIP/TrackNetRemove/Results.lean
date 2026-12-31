import GeneralDeltaIP.TrackNetRemove.Basic
import GeneralDeltaIP.TrackNetTrim.Results

/-! # At most one of the disjoint paths needs the direct edge -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem removeTrack : RemoveTrack := removeTrack_of_trim truncate isolate

theorem omitDirect : OmitDirect := omitDirect_of_remove removeTrack

end GroupOptimization.GeneralDeltaIP.TrackNet

import GeneralDeltaIP.TrackGround.Basic
import GeneralDeltaIP.TrackSafeTeeth.Results

/-! # Grounded steering for a rectangular mesh -/

namespace GroupOptimization.GeneralDeltaIP.Tracks

theorem groundLanes : GroundLanes := groundLanes_of_safe safeTeeth

end GroupOptimization.GeneralDeltaIP.Tracks

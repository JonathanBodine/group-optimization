import GeneralDeltaIP.TrackWallMesh.Basic
import GeneralDeltaIP.TrackWall.Results

/-! # A rectangular mesh on the trimmed wall -/

namespace GroupOptimization.GeneralDeltaIP.Tracks

theorem wallMesh : WallMesh := wallMesh_of_parts wallPoints wallSteps wallLine

end GroupOptimization.GeneralDeltaIP.Tracks

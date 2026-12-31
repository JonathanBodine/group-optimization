import GeneralDeltaChallenges.RationalWallRoute
import GeneralDeltaIP.RationalWallStart.Results
import GeneralDeltaIP.WallRoute.Results

/-! # Assembly after choosing the intermediate wall property -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RationalWall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem route : Route :=
  fun P build finish ↦ Wall.crossingRoute (Wall.combine P (firstStep P build) finish)

end GroupOptimization.GeneralDeltaIP.RationalWall

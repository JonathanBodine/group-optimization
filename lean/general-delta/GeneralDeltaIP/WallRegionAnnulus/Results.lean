import GeneralDeltaIP.WallRegionAnnulus.Core
import GeneralDeltaIP.WallRegionSlice.Results

/-! # Independence on opposite sides of a vacant band -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem annulus : Annulus := annulus_of_slice slice

end GroupOptimization.GeneralDeltaIP.WallRegion

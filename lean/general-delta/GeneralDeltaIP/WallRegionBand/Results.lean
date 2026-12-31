import GeneralDeltaIP.WallRegionBand.Core
import GeneralDeltaIP.WallRegionLong.Results

/-! # Labels meeting the middle of a square band stay in one component -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem band : Band := band_of_longBelt longBelt

end GroupOptimization.GeneralDeltaIP.WallRegion

import GeneralDeltaIP.WallRegionDiameter.Core
import GeneralDeltaIP.WallRegionAnnulus.Results
import GeneralDeltaIP.WallRegionHole.Results

/-! # Bounded diameter for pieces away from the perimeter -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem enclosed : Enclosed := enclosed_of_annulus annulus hole partition

theorem diameter : Diameter := diameter_of_enclosed enclosed

end GroupOptimization.GeneralDeltaIP.WallRegion

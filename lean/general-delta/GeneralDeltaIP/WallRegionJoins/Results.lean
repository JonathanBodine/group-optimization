import GeneralDeltaIP.WallRegionJoins.Core
import GeneralDeltaIP.WallRegionReflect.Results

/-! # Transferring a connected family of pieces to the marked list -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem components : Components := components_of_reflect reflect

end GroupOptimization.GeneralDeltaIP.WallRegion

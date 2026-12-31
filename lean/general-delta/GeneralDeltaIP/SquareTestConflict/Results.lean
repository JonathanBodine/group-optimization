import GeneralDeltaIP.SquareTestConflict.Basic
import GeneralDeltaIP.SquareTestCost.Results
import GeneralDeltaIP.SquareTestEdit.Results

/-! # The remaining simultaneous configuration test -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.SquareTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem editGrid : EditGrid := editGridOf editFlags

theorem perimeterRoute : PerimeterRoute := perimeterRouteOf editGrid editCost

end GroupOptimization.GeneralDeltaIP.SquareTest

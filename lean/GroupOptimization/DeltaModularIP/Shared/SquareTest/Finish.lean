import GroupOptimization.DeltaModularIP.Shared.RailRead.Finish

/-! # The perimeter and spoke bounds -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.SquareTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem conflict : Conflict := RailRead.conflictOf RailRead.bound

theorem perimeter : Perimeter := perimeterRoute conflict

theorem spokes : Spokes := spokesOfPerimeter perimeter

end GroupOptimization.DeltaModularIP.Shared.SquareTest

end

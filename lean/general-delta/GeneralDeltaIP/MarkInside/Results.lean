import GeneralDeltaIP.MarkInside.Pieces
import GeneralDeltaIP.MarkInnerTest.Results

/-! # Joining the three corners to the boundary -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

theorem innerArms : InnerArms := inner_of_test innerTest

end GroupOptimization.GeneralDeltaIP.Mark

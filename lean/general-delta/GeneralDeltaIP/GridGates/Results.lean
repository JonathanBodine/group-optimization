import GeneralDeltaIP.GridGates.Build
import GeneralDeltaIP.GridThinning.Results

/-! # A common bit for two masks on a right circuit -/

namespace GroupOptimization.GeneralDeltaIP.Grid

theorem rightGate : RightGate := rightGate_of_twoMasks twoMasks

end GroupOptimization.GeneralDeltaIP.Grid

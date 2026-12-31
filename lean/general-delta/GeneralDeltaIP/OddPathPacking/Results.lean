import GeneralDeltaIP.OddPathPacking.Basic
import GeneralDeltaIP.MatchBarrier.Results
import GeneralDeltaIP.BlocksPaths.Results
import GeneralDeltaIP.BarrierSize.Results

/-! # Odd terminal path packing in the two-sheeted lift -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Function DirectedPaths
open scoped Classical

theorem oddPathPacking : OddPathPacking :=
  oddPathPacking_of_barrier matchBarrier barrierSize blocksPaths

end GroupOptimization.GeneralDeltaIP.Flow

import GeneralDeltaIP.RouteTyped.Assembly
import GeneralDeltaIP.RouteMarks.Results
import GeneralDeltaIP.RouteReserve.Results

/-! # Reserving one exterior center for each exterior mark type -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Routing

open Finset Function Signed
open scoped Classical

theorem markRouting : MarkRouting := markRouting_of_separation markSeparation shiftRoots

end GroupOptimization.GeneralDeltaIP.Routing

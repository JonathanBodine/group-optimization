import GeneralDeltaIP.RouteLargest.Basic
import GeneralDeltaIP.RouteCorner.Results

/-! # Extending free terminal sets -/

namespace GroupOptimization.GeneralDeltaIP.Routing

theorem largest : Largest := largest_of_corner corner

theorem extendFree : ExtendFree := extendFree_of_largest largest (fun full small ↦ selfLow full small)

end GroupOptimization.GeneralDeltaIP.Routing

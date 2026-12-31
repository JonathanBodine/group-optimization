import GeneralDeltaIP.RouteMarks.Basic
import GeneralDeltaIP.RouteRaise.Results

/-! # Mark separation using saturation and lifting of enclosures -/

namespace GroupOptimization.GeneralDeltaIP.Routing

theorem markSeparation : MarkSeparation := markSeparation_of_raise saturate raise

end GroupOptimization.GeneralDeltaIP.Routing

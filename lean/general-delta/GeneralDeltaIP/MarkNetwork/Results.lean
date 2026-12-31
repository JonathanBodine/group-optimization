import GeneralDeltaIP.MarkNetwork.Boundary
import GeneralDeltaIP.MarkNetwork.Reduction
import GeneralDeltaIP.MarkBorder.Results

/-! # From the graph step to retained exterior panels -/

namespace GroupOptimization.GeneralDeltaIP.Mark

theorem viaGraphs : ViaGraphs := GraphReduction.via_graphs boundaryRank

end GroupOptimization.GeneralDeltaIP.Mark

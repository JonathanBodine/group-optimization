import GeneralDeltaIP.StarAtlas.Results
import GeneralDeltaIP.StarSpan.Results

/-! # Local signed comparisons with all vertex labels retained -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.StarRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem near : Near := near_of binarySpan

end GroupOptimization.GeneralDeltaIP.StarRepair

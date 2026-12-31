import GeneralDeltaIP.ReachCode.Results
import GeneralDeltaIP.PeelFlow.Results

/-! # Extracting a low-loss route without an external path algorithm -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Peel

open Finset
open scoped Classical

theorem allResiduals : Residual := residual thinRoute

theorem extractPath : CheapPath := cheapPath thinRoute

end GroupOptimization.GeneralDeltaIP.Stable.Peel

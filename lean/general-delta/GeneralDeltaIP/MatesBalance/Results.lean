import GeneralDeltaIP.MatesBalance.Basic
import GeneralDeltaIP.MatesSum.Results
import GeneralDeltaIP.MatesFill.Results

/-! # Preservation of the weighted homogeneous tests -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem conserved : Conserved := conservedOf gapSum shores fill

end GroupOptimization.GeneralDeltaIP.Mates

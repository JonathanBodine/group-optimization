import GeneralDeltaIP.RuralPeel.Basic
import GeneralDeltaIP.RuralOuter.Results

/-! # The remaining graph with its longer rim -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem peel : Peel := peelOf outer

end GroupOptimization.GeneralDeltaIP.Rural

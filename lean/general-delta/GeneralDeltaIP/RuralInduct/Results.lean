import GeneralDeltaIP.RuralInduct.Basic
import GeneralDeltaIP.RuralDrop.Results
import GeneralDeltaIP.RuralChoose.Results
import GeneralDeltaIP.RuralRotate.Results
import GeneralDeltaIP.RuralStrip.Results

/-! # A finite induction principle for a rim with no crossing -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem chooseFace : Choose := chooseFaceOf rotate labels

theorem inductionRule : Induct := inductOf rotate remove drop chooseFace twoEnds smaller

end GroupOptimization.GeneralDeltaIP.Rural

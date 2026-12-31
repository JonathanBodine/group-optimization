import GeneralDeltaIP.ForestLocal.Basic
import GeneralDeltaIP.ForestRead.Results
import GeneralDeltaIP.ForestSwitch.Results
import GeneralDeltaIP.ForestNormalize.Results
import GeneralDeltaIP.ForestPivots.Results
import GeneralDeltaIP.ForestResolve.Results

/-! # A three-view gluing theorem with fixed endpoints -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem install : Install := install_of columns switchSigns adapt normalize

theorem glue : Glue := glue_of columns normalize install pivotRank resolve

end GroupOptimization.GeneralDeltaIP.ForestLift

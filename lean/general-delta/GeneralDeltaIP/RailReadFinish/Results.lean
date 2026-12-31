import GeneralDeltaIP.RailReadFinish.Basic
import GeneralDeltaIP.RailReadSplit.Results
import GeneralDeltaIP.RailReadWeights.Results
import GeneralDeltaIP.RailReadCombine.Results

/-! # The two samples force one nonregular layer per ladder -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RailRead

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem separate : Separate := separateOf fold

theorem combine : Combine := combineOf constraint groupFitResult groupRead

theorem bound : Bound := boundOf separate combine poolInj

end GroupOptimization.GeneralDeltaIP.RailRead

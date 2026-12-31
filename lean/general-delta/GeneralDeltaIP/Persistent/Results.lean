import GeneralDeltaIP.Persistent.Induction
import GeneralDeltaIP.CriticalStep.Results

/-! # The physical feedback problem reduces to excluding persistent centers -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

theorem criticalReduction : CriticalReduction := feedback_of_critical criticalStep

end GroupOptimization.GeneralDeltaIP.Flow

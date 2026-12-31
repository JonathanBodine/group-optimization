import GeneralDeltaIP.RolesMoving.Results
import GeneralDeltaIP.RolesNear.Results
import GeneralDeltaIP.RolesClassify.Results
import GeneralDeltaIP.RolesHit.Results

/-! # Order and alignment of the lines through sampled positions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Roles

open Finset Function Filter
open scoped Classical

theorem classify : Classify := classifyOf hit

theorem translate : Translate := translateOf nearFacts

end GroupOptimization.GeneralDeltaIP.Roles

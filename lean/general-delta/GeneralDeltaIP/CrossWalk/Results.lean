import GeneralDeltaIP.CrossTimedCycle.Results
import GeneralDeltaIP.CrossReturn.Results

/-! # Comparing spatial components -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Cross

open Finset Function Filter
open scoped Classical

theorem noReturn : NoReturn := noReturnOf noTimedCycle

theorem beforeLaws : Before := beforeOf noReturn

end GroupOptimization.GeneralDeltaIP.Cross

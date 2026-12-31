import GeneralDeltaIP.OrientedNext.Results
import GeneralDeltaIP.OrientedPass.Results
import GeneralDeltaIP.OrientedSite.Results

/-! # The neighbor across an interior gap moves along the same track -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Oriented

open Finset Function Filter
open scoped Classical

theorem passageExists : Passage := passageOf nextGap uniqueGap

end GroupOptimization.GeneralDeltaIP.Oriented

import GeneralDeltaIP.OrientedAtSite.Results
import GeneralDeltaIP.OrientedFirst.Results
import GeneralDeltaIP.OrientedEnclose.Results

/-! # Identifying the entry reading at a site -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Oriented

open Finset Function Filter
open scoped Classical

theorem firstFace : Oriented.First := firstOf atSite

end GroupOptimization.GeneralDeltaIP.Oriented

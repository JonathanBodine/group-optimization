import GeneralDeltaIP.AlignmentTwins.Basic
import GeneralDeltaIP.AlignmentNeighbors.Results
import GeneralDeltaIP.AlignmentLocal.Results

/-! # Contact pairs, identical jump rows and neighboring sites -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Alignment

open Finset Function Filter
open scoped Classical

theorem second : Second := secondOf noSingleton

theorem twins : Twins := twinsOf noSingleton substitute

theorem neighbors : Neighbors := neighborsOf second twins

end GroupOptimization.GeneralDeltaIP.Alignment

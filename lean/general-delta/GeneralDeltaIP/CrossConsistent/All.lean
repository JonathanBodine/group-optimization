import GeneralDeltaIP.CrossConsistent.Results
import GeneralDeltaIP.SampleLists.Results

/-! # Finite restrictions of the sampled pattern repeat arbitrarily often -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Cross

open Finset Function Filter
open scoped Classical

theorem observationConsistency : Consistent := consistentOf Sample.lists

end GroupOptimization.GeneralDeltaIP.Cross

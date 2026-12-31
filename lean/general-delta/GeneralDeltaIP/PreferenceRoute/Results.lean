import GeneralDeltaChallenges.PreferenceRoute
import GeneralDeltaIP.PreferenceProofs.Results
import GeneralDeltaIP.PartnersUniform.Results
import GeneralDeltaIP.PairDualUniform.Results
import GeneralDeltaIP.TimedPaths.Results
import GeneralDeltaIP.BorderPivot.Results

/-! # The two local tests suffice for the uniform width bound -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Preference

open Finset Function Filter
open scoped Classical

theorem pathRoute : PathRoute := fun contact single ↦
  PairDual.fromPairs (Partners.fromProposals contact single proposals)

theorem widthRoute : WidthRoute := fun contact single ↦
  Border.uniqueFromChart (Timed.fromPaths (pathRoute contact single))

end GroupOptimization.GeneralDeltaIP.Preference

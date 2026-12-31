import GeneralDeltaIP.TransferSwitch.Results
import GeneralDeltaIP.PreferenceRoute.Results

/-! # A uniform width bound for unique labelled minors -/

namespace GroupOptimization.GeneralDeltaIP

theorem PairDual.uniform : PairDual.Uniform :=
  Partners.fromProposals Alignment.contactBound Alignment.singleTest Preference.proposals

theorem Timed.pathBound : Timed.PathBound := PairDual.fromPairs PairDual.uniform

theorem Border.bounded : Border.Bounded := Timed.fromPaths Timed.pathBound

theorem Strip.uniqueWidth : Strip.UniqueWidth := Border.uniqueFromChart Border.bounded

end GroupOptimization.GeneralDeltaIP

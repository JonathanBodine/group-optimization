import GeneralDeltaIP.PreferenceMinimum.Results
import GeneralDeltaIP.PreferenceTurn.Results
import GeneralDeltaIP.PreferenceFirst.Results
import GeneralDeltaIP.PreferenceClosest.Results
import GeneralDeltaIP.PreferenceFaithful.Results

/-! # A rule on all finite frames -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Preference

open Finset Function Filter
open scoped Classical

theorem firstChoice : FirstChoice := firstChoiceOf failure Preference.compare

theorem closest : Closest := closestOf firstChoice Preference.compare

theorem faithful : Faithful := faithfulOf closest turnOfTrack

theorem proposals : Partners.Proposals := fun h k ↦ ⟨_,faithful h k⟩

end GroupOptimization.GeneralDeltaIP.Preference

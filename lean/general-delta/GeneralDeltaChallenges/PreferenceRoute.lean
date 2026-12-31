import GeneralDeltaChallenges.PreferenceLeast
import GeneralDeltaChallenges.BorderPivot

/-! # From the contact tests to unique minor width -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Preference

open Finset Function Filter
open scoped Classical

open GroupOptimization.GeneralDeltaIP.Alignment

def PathRoute : Prop := ContactBound → SingleTest → Timed.PathBound

def WidthRoute : Prop := ContactBound → SingleTest → Strip.UniqueWidth

end GroupOptimization.GeneralDeltaIP.Preference

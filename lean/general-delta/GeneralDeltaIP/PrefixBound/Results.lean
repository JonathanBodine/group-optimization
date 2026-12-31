import GeneralDeltaIP.PrefixSeparate.Results
import GeneralDeltaIP.PrefixTouch.Results
import GeneralDeltaIP.PrefixSame.Results
import GeneralDeltaIP.PrefixCentral.Results
import GeneralDeltaIP.PrefixMissing.Results
import GeneralDeltaIP.PrefixRestrict.Results
import GeneralDeltaIP.PrefixExtra.Results
import GeneralDeltaIP.PrefixJoint.Results

/-! # Correcting adjacent changes in the presence of all prefixes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PrefixTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem touch : Touch := touchOf separate uniqueRemoval

theorem two : Two := twoOf touch

theorem central : Central := centralOf sameTemplate

theorem missing : Missing := missingOf central

theorem joint : Joint := jointOf recover missing two

theorem withPrefixes : WithPrefixes := withPrefixesOf restrictRows joint extra

end GroupOptimization.GeneralDeltaIP.PrefixTest

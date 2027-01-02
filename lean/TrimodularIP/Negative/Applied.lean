import TrimodularIP.Negative.OneSign
import TrimodularIP.Representatives.Marked
import TrimodularIP.Representatives.Representative

/-!
# §9 with the representative and switching inputs discharged
-/

namespace GroupOptimization.TrimodularIP

open Representatives

theorem negativeGains_of_integral (hI : IntegralDecompositions) : NegativeGains :=
  negativeGains hI coloringSwitchMarks

theorem oneSign_of_integral (hI : IntegralDecompositions) : ReductionToNonnegativeGains :=
  reductionToNonnegativeGains hI coloringSwitchMarks representativeFromSplit

theorem mass_of_integral_positive (hI : IntegralDecompositions) (hp : PositiveGains) :
    WeightOfChargedCircuits :=
  weightOfChargedCircuits_of_onesign (oneSign_of_integral hI) hp

end GroupOptimization.TrimodularIP

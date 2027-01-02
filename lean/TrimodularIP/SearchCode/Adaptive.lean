import TrimodularIP.SearchCode.Fractional
import TrimodularIP.TestCode.Timed
import TrimodularIP.FallbackCode.Applied

/-! # The same threshold program at every trial value -/

namespace GroupOptimization.TrimodularIP.UnitBox

/-- The enumeration quota is part of the paid input, with no upper bound
on the trial in the program or in the correctness hypothesis. -/
theorem paddedTests : PaddedTests :=
  paddedTests_of_fractional (fractionalTrials FallbackCode.timedPriced FallbackCode.timedFallback)

end GroupOptimization.TrimodularIP.UnitBox

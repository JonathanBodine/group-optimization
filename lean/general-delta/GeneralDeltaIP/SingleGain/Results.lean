import GeneralDeltaIP.CircuitGain.Results
import GeneralDeltaIP.CircuitStep.Results
import GeneralDeltaIP.ScalarSplitting.Results

/-! # A direct proof of conformal splitting for one gain row over TU equations -/

namespace GroupOptimization.GeneralDeltaIP.Gain

theorem singleGain : SingleGain := by
  intro N h d T W tu full bound
  exact scalarSplitting T W (circuitStep T _ tu (circuitGainBound T W full bound))

end GroupOptimization.GeneralDeltaIP.Gain

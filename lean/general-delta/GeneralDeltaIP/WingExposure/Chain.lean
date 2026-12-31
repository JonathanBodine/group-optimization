import GeneralDeltaIP.WingChart.Results
import GeneralDeltaIP.WingPattern.Results
import GeneralDeltaIP.WingPath.Results
import GeneralDeltaIP.WingSingleton.Results

/-! # From pivot exchange to singleton live classes -/

namespace GroupOptimization.GeneralDeltaIP.Wing

theorem noMixed : NoMixed := noMixed_of_exchange exchange

theorem noPath : NoPath := noPath_of_exchange exchange noMixed

theorem singleton : Singleton := singleton_of_noPath noPath

end GroupOptimization.GeneralDeltaIP.Wing

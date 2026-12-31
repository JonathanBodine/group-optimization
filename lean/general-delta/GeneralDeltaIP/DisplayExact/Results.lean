import GeneralDeltaIP.DisplayExact.Basic
import GeneralDeltaIP.DisplayFactor.Results

/-! # Displayed pricing with a fixed number of exact gain rows -/

namespace GroupOptimization.GeneralDeltaIP.Gain

theorem displayExact : DisplayExact := displayExactOfFactor displayFactor

end GroupOptimization.GeneralDeltaIP.Gain

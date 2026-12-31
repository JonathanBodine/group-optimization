import GeneralDeltaIP.FlapsDetect.Basic
import GeneralDeltaIP.Flaps.Results

/-! # Node pairs are distinct detectable readings -/

namespace GroupOptimization.GeneralDeltaIP.Flaps

theorem distinct : Distinct := distinctOfRelatives relatives

theorem detect : Detect := detectOfRelatives relatives attain

end GroupOptimization.GeneralDeltaIP.Flaps

import GeneralDeltaIP.Minimum.Shore
import GeneralDeltaIP.Minimum.Family

/-! # Failure of bounded distance forces a uniformly controlled family -/

namespace GroupOptimization.GeneralDeltaIP.Minimum

theorem obstructionFamily : ObstructionFamily := obstructionFamily_of_shore shoreBound

end GroupOptimization.GeneralDeltaIP.Minimum

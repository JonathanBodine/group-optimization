import GeneralDeltaIP.TorsoTrim.Basic
import GeneralDeltaIP.Torso.Results

/-! # A torso with four external neighbors for every nonempty interior set -/

namespace GroupOptimization.GeneralDeltaIP.Torso

theorem trim : Trim := trimOfTrace trace

theorem reduce : Reduce := reduceOfTrim trim

end GroupOptimization.GeneralDeltaIP.Torso

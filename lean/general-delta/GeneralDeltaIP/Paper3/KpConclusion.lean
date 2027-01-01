import GeneralDeltaIP.Paper3.KpBalance
import GeneralDeltaIP.Paper3.KpLocalize

/-! # Theorem 3.14. Uniform approximation and the controlled-shore consequence -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

theorem uniformClique : UniformClique :=
  uniformReduction.2.2.mpr fun k ↦
    Kp.tighten k (Kp.balance k) (Kp.localize (Kp.secondFlag k))

end GroupOptimization.GeneralDeltaIP.Paper.S3

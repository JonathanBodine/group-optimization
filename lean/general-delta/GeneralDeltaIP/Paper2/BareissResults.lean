import GeneralDeltaChallenges.Paper2Bareiss
import GeneralDeltaIP.Paper2.BareissOutput
import GeneralDeltaIP.Paper2.BareissBorder
import GeneralDeltaIP.Paper2.BareissHNF

/-! # Theorem 2.4, fraction-free elimination, bordering and completion -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S2

theorem fractionFreeLinearAlgebra : FractionFreeLinearAlgebra :=
  ⟨Bareiss.rankAndAdjugate, Bareiss.bordering, Bareiss.Completion.euclideanHNF⟩

end GroupOptimization.GeneralDeltaIP.Paper.S2

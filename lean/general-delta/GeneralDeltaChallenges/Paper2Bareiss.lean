import GeneralDeltaChallenges.Paper2BareissRank
import GeneralDeltaChallenges.Paper2BareissBorder
import GeneralDeltaChallenges.Paper2BareissHNF

/-! # Theorem 2.4, exact linear algebra in the deterministic arithmetic model -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S2

def FractionFreeLinearAlgebra : Prop :=
  Bareiss.RankAndAdjugate ∧ Bareiss.Bordering ∧ Bareiss.Completion.EuclideanHNF

end GroupOptimization.GeneralDeltaIP.Paper.S2

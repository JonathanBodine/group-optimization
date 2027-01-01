import GeneralDeltaChallenges.Paper6Primitives
import GeneralDeltaIP.Paper6.ShoreSolve
import GeneralDeltaIP.Paper6.Tolls
import GeneralDeltaIP.Paper6.OrderSolve
import GeneralDeltaIP.Paper6.Short

/-! # Lemma 6.8 -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S6

theorem primitives : Primitives := ⟨Shore.minimization,Tolls.vertexTolls,Orders.diagrams,Orders.shortPotentials⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6

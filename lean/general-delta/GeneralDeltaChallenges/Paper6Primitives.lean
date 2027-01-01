import GeneralDeltaChallenges.Paper6Shore
import GeneralDeltaChallenges.Paper6Tolls
import GeneralDeltaChallenges.Paper6Short

/-! # Lemma 6.8, the three strongly polynomial flow primitives -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S6

def Primitives : Prop := Shore.Minimization ∧ Tolls.VertexTolls ∧ Orders.Diagrams ∧
  Orders.ShortPotentials

end GroupOptimization.GeneralDeltaIP.Paper.S6

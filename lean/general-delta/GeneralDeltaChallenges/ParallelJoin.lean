import GeneralDeltaChallenges.DisplayJoin
import GeneralDeltaChallenges.Parallel

/-! # Parallel families on the two shores of a display join -/

namespace GroupOptimization.GeneralDeltaIP.Terminals

open DisplayTree

def ParallelJoin : Prop :=
  ∀ (P Q : Gain.Family) {n : ℕ} (X : Finset (Fin n))
    (V : Rational X.card) (Y : Rational Xᶜ.card),
    P _ V → Q _ Y → Flow.Parallel P Q n (DisplayTree.assemble X V Y)

end GroupOptimization.GeneralDeltaIP.Terminals

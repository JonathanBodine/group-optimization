import OAI.Optimization.LinearProgramming.PriceGame.StatesRounding
import OAI.Optimization.LinearProgramming.Recovery.Restart

/-! # Restarting an extremal-sign learner on a geometric label service

After every restart, a completed epoch may use its own extension of the compressed
costs. Only its range and winning sign are shared with the other epochs (§2.3).
-/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace States
namespace Restart

open OAI.Optimization.LinearProgramming.Recovery
open OAI.Optimization.LinearProgramming.PriceGame.States.Rounding

variable {N : ℕ} {anchor : Fin N}

/-- Predicate promised by the geometric label test: a target within two units of the
winning-side minimum is labeled by that sign. -/
def nearTwo (d : Instance N anchor) (q : Query N) : Prop :=
  q.index ∈ d.active ∧ ∀ j ∈ d.active, d.cost q.index + d.signedPrice (q.prices q.index : ℝ) ≤
    d.cost j + d.signedPrice (q.prices j : ℝ) + 2

end Restart
end States
end PriceGame
end LinearProgramming
end Optimization
end OAI

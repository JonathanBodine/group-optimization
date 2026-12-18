import OAI.Optimization.LinearProgramming.PriceGame.StatesFeedback
import GroupOptimization.LP.Basic
import OAI.Optimization.LinearProgramming.PriceGame.ComputationIO

/-! The complete wire cost of each feedback vector, including branch-dependent free labels. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame

variable {N : ℕ} {α : Type*} {B : ℕ}

/-- All individual prices in a query obey the binary encoding bound of the arithmetic RAM. -/
def PricesBounded (B : ℕ) (q : Query N) : Prop := ∀ i, RAM.ratBits (q.prices i) ≤ B

theorem Computation.allQueries_mono (P Q : Query N → Prop) (f : ∀ q, P q → Q q)
    (p : Computation N α) (hp : p.AllQueries P) : p.AllQueries Q := by
  induction p with
  | pure => exact True.intro
  | ask q next ih => exact ⟨f q hp.1, fun b => ih b (hp.2 b)⟩

end PriceGame
end LinearProgramming
end Optimization
end OAI

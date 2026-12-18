module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.MinorSets

/-!
# Corollary 15.7. Equations with variable bounds
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM.Machine

/-- Corollary 15.7 (Equations with variable bounds).
For fixed G, solve Ax = b with integral b and variable intervals in deterministic strongly
polynomial time under the rank-order restriction alone, without a gcd assumption or a supplied
parameter. -/
theorem equationsWithVariableBounds :
    ∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ I : Center.Data, (I.L.G ≃+ G) →
        -- This is (1.1) with the rank-order promise on A in place of total unimodularity.
        RankOrderPromise I.sys.T → Solves q d e I.size I.input I.problem.Correct := by
  sorry

end GroupConstrainedIP
end GroupOptimization

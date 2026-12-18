module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.MinorSets

/-!
# Proposition 15.8. Testing the rank-order promises
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM GroupSFM.Machine IP Matrix

/-- Proposition 15.8 (Testing the rank-order promises).
Test whether all rank-order minors lie in S(a) for some permitted integer a, as in
Corollary 15.7, and test the promise of Theorem 15.6, which additionally requires gcd one.
Both tests run in deterministic strongly polynomial time given only the integral matrix. -/
theorem testingRankOrderPromises :
    Tests (fun A ↦ Primitive A ∧ RankOrderPromise A) ∧ Tests RankOrderPromise := by
  sorry

end GroupConstrainedIP
end GroupOptimization

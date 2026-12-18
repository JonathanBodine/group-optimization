module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.Minimizer

/-!
# Corollary B.2. Testing total unimodularity
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM.Machine Polyhedra

/-- Corollary B.2 (Testing total unimodularity).
Decide total unimodularity of an explicit integral matrix in deterministic strongly polynomial
time. -/
theorem testingTotalUnimodularity : Tests TotallyUnimodular := by
  sorry

end GroupConstrainedIP

end GroupOptimization

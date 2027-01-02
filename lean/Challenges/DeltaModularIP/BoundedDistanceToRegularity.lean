module

public import Challenges.DeltaModularIP.Regularity

/-!
# Theorem A. Bounded distance to regularity of binary reductions
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

/-- Theorem A (Bounded distance to regularity of binary reductions). At bounded μ, every coordinate
minor of the binary reduction or its dual is within a common bound C of a regular space. From a
basis of the minor alone, find a full-row-rank TU witness within C in polynomial bit time. -/
theorem boundedDistanceToRegularity (D : ℕ) (hD : 1 ≤ D) :
    ∃ C : ℕ, RegularBound D C := by
  sorry

end GroupOptimization.DeltaModularIP

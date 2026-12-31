import GeneralDeltaChallenges.PotentialReduction

/-! # The sole outstanding factor program and its consequences -/

namespace GroupOptimization.GeneralDeltaIP.Terminals

def AfterPotential : Prop :=
  FlowPricing → Pricing.BinarySolver ∧ Pricing.Remaining ∧ DistanceSolver ∧
    GeneralDelta ∧ (∀ D : ℕ, 1 ≤ D → ReplayableAt D) ∧ (∀ D, FractionalAt D)

end GroupOptimization.GeneralDeltaIP.Terminals

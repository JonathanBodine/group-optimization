import GeneralDeltaChallenges.Assembly

/-! # One remaining algorithmic input after the uniform comparison -/

namespace GroupOptimization.GeneralDeltaIP

def AfterComparison : Prop :=
  Pricing.Remaining →
    GeneralDelta ∧ (∀ D : ℕ, 1 ≤ D → ReplayableAt D) ∧ (∀ D, FractionalAt D)

end GroupOptimization.GeneralDeltaIP

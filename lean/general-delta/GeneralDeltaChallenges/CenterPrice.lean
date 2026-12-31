import GeneralDeltaChallenges.BasePricing
import GeneralDeltaChallenges.Pricing

/-! # Passing from base pricing to binary equation optimization -/

namespace GroupOptimization.GeneralDeltaIP.Gain

/-- The distance bound is a promise. The display carries no witness. -/
def closeDisplay (a : ℕ) : Encoding := fun _ X _ ↦ d₂ X ≤ a

/-- A base solver for this promise handles the original equation input,
including binary pins, without any extra data. -/
def CenterPrice : Prop :=
  ∀ D g a, BasePricingAt (closeDisplay a) D g → Pricing.BinarySolverAt D g a

end GroupOptimization.GeneralDeltaIP.Gain

import GeneralDeltaChallenges.ReadingProgram

/-! # Pricing near a supplied signed incidence display -/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

def SignedNear : Prop := ∀ D g k, 0 < D → DisplayPricingAt (supplied D) D g k

end GroupOptimization.GeneralDeltaIP.Gain.Reading

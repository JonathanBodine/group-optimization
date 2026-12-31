import GeneralDeltaChallenges.DisplayProduct

namespace GroupOptimization.GeneralDeltaIP.Terminals

def PriceProducts : Prop :=
  ∀ (E : Gain.Encoding) (h D g : ℕ), 0 < D → Gain.BasePricingAt E D g →
    Gain.BasePricingAt (DisplayTree.products E h) D g

end GroupOptimization.GeneralDeltaIP.Terminals

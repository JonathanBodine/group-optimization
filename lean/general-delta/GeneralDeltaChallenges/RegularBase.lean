import GeneralDeltaChallenges.ReadingProgram
import GeneralDeltaChallenges.PartPinning

/-! # Pricing regular equation spaces and their products with signed readings -/

namespace GroupOptimization.GeneralDeltaIP.Gain

/-- A regular equation space needs no auxiliary display data. -/
def regularDisplay : Encoding := fun N X _ ↦ TUFamily N X

def RegularBase : Prop := ∀ D, BasePricing regularDisplay D

def RegularSigned : Prop :=
  ∀ D g k, 0 < D →
    DisplayPricingAt (productDisplay regularDisplay (Reading.supplied D) D) D g k

end GroupOptimization.GeneralDeltaIP.Gain

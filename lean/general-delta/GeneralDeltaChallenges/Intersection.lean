import GeneralDeltaChallenges.Binary
import GeneralDeltaChallenges.Cap
import Mathlib.Data.Nat.Choose.Basic

/-! # Cap under intersection and sum

The common constraint space in supplied-comparison pricing can have
large dimension. Only the dimensions lost from the two spaces enter
the binomial coefficient of 4970cce357ec2835(2).
-/

namespace GroupOptimization.GeneralDeltaIP.Intersection

open Cap Binary Module

def Estimate : Prop :=
  ∀ {ι : Type} [Fintype ι] (X Y : Submodule ℚ (ι → ℚ)),
    let a := finrank ℚ ↥(X ⊔ Y) - finrank ℚ X
    let b := finrank ℚ ↥(X ⊔ Y) - finrank ℚ Y
    rho (X ⊓ Y) ≤ (a + b).choose a * rho X * rho Y

/-- Duality gives the same estimate for the sum. -/
def DistanceBound : Prop :=
  ∀ {ι : Type} [Fintype ι] (X Y : Submodule ℚ (ι → ℚ)) (k : ℕ),
    distance X Y ≤ k →
      max (rho (X ⊓ Y)) (rho (X ⊔ Y)) ≤ (2*k).choose k * rho X * rho Y

end GroupOptimization.GeneralDeltaIP.Intersection

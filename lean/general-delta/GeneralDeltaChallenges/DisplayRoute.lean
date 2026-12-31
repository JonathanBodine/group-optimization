import GeneralDeltaChallenges.DisplayProduct
import GeneralDeltaChallenges.Assembly

/-! # Sufficient pricing on bounded products of clean centers -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open Finset Matrix Module Function
open Binary Saturation Cap
open scoped Classical

open Gain

def capLimit (t h : ℕ) := (t+1)^(2^h)

def ProductCap : Prop :=
  ∀ t h n L y, products (nucleus t) h n L y → rho L ≤ capLimit t h

/-- The auxiliary data present an approximation R, while prices, group
labels, pins and right sides still refer to the original system. -/
def CenterRoute : Prop :=
  ∀ (D g a : ℕ), BasePricingAt (prepared (level D a) (level D a)) D g →
    Pricing.BinarySolverAt D g a

def ProductRoute : Prop :=
  (∀ D, 4 ≤ D → ∀ a, BasePricingAt (prepared (level D a) (level D a)) D D) →
    GeneralDelta ∧ (∀ D : ℕ, 1 ≤ D → ReplayableAt D) ∧ (∀ D, FractionalAt D)

end GroupOptimization.GeneralDeltaIP.DisplayTree

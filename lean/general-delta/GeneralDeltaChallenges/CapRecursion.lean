import GeneralDeltaChallenges.CutPrice
import GeneralDeltaChallenges.RegularBase
import GeneralDeltaChallenges.Assembly

/-! # A replaceable recursive pricing interface -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

namespace Cut

/-- A leading bit says which type of data follows it. -/
def choice (P Q : Encoding) : Encoding := fun n X y ↦
  (∃ z, y = .pair (.bit false) z ∧ P n X z) ∨
  (∃ z, y = .pair (.bit true) z ∧ Q n X z)

def ChoicePrice : Prop :=
  ∀ (P Q : Encoding) D g, BasePricingAt P D g → BasePricingAt Q D g →
    BasePricingAt (choice P Q) D g

/-- A decomposition can return a small cut with both private sections
nonregular, or solve the remaining task using a different display.
The second alternative may itself include further cases. -/
def Decomposition : Prop :=
  ∀ D a : ℕ, 2 ≤ D → ∃ (k : ℕ) (P : Encoding),
    ConvertAt (closeDisplay a) (choice (privateCut a k) P) D ∧ BasePricing P D

def Recurse : Prop := Decomposition → Pricing.BinarySolver

def Regime : Prop :=
  ∀ (P : Encoding) D C g k, 0 < D → D ≤ C →
    ConvertAt P (nearby false (productDisplay regularDisplay (Reading.supplied C) C) C k) D →
    BasePricingAt P D g

def Combine : Prop := BoundedDistance → Decomposition → GeneralDelta

end Cut

end GroupOptimization.GeneralDeltaIP.Gain

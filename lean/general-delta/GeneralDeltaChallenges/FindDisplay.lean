import GeneralDeltaChallenges.PairPricing

/-! # Finding a comparison and pricing the result -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

variable {n p : ℕ}

/-- When the flag is true, the comparison must contain the equation
space. Otherwise it need only have small rational distance. -/
def nearby (above : Bool) (E : Encoding) (C k : ℕ) : Encoding := fun n X z ↦
  ∃ B : Block n, z = B.input ∧ B.Ready E C ∧
    Binary.distance X (rowSpace B.T) ≤ k ∧ (above = true → X ≤ rowSpace B.T)

def matrixRequest (H : Matrix (Fin p) (Fin n) ℤ) (z : Value) : Value :=
  .pair (.pair (.idx 1) (.rat 1)) (.pair (.idx n) (.pair (.integerMatrix H) z))

/-- Access to H and any original auxiliary information. The finder
does not see prices, pins, group data or the right hand side. -/
def ConvertAt (P Q : Encoding) (D : ℕ) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ {n p : ℕ} (H : Matrix (Fin p) (Fin n) ℤ) (z : Value),
    LinearIndependent ℚ (overQ H).row → rho (rowSpace H) ≤ D → P n (rowSpace H) z →
    let u := matrixRequest H z
    Runs q d e (cost u) u (Q n (rowSpace H))

def ConvertPricing : Prop :=
  ∀ (P Q : Encoding) D g, ConvertAt P Q D → BasePricingAt Q D g → BasePricingAt P D g

def UseNearby : Prop :=
  ∀ (E : Encoding) D C g k, D ≤ C → DisplayPricingAt E C g k →
    BasePricingAt (nearby false E C k) D g

end GroupOptimization.GeneralDeltaIP.Gain

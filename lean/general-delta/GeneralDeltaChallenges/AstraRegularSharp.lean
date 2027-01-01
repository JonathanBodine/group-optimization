import GeneralDeltaChallenges.AstraRegularPacking
import GeneralDeltaChallenges.Paper3Width

/-! # Sharpness of the layer bound -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Binary Saturation Cap Paper.S3 GroupOptimization.GeneralDeltaIP.Flag

/-- 5.6. Includes the zero-dimensional witness. -/
def SharpLayers : Prop :=
  ValuationBounds ∧ ∀ t : ℕ, ∃ L : Submodule ℚ (Fin (14*t) → ℚ),
    rho L = 2^t ∧ nu L = t ∧ nonregularity (modTwo L) = 2*t

/-- 5.8. The lower bound applies to any uniform bound on the inputs
themselves and thus to any bound also covering minors and duals. -/
def SharpDistance : Prop :=
  ∀ D : ℕ, 1 ≤ D →
    (∃ L : Submodule ℚ (Fin (14 * Nat.log 2 D) → ℚ),
      rho L ≤ D ∧ Nat.log 2 D ≤ regularDistance (modTwo L)) ∧
    ∀ C : ℤ, (∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
      rho L ≤ D → (regularDistance (modTwo L) : ℤ) ≤ C) → (Nat.log 2 D : ℤ) ≤ C

end GroupOptimization.GeneralDeltaIP.Astra.Regular

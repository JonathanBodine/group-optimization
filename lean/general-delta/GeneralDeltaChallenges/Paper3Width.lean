import GeneralDeltaChallenges.Paper3Valuation
import GeneralDeltaChallenges.Width

/-! # Statements for the determinant and branch-width bounds in §3.1 -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Saturation Cap Module GroupOptimization.GeneralDeltaIP.Flag

/-- Theorem 3.2. Use addition for the two-sided cut comparison. -/
def ValuationBounds : Prop :=
  ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
    nonregularity (modTwo L) ≤ 2 * nu L ∧
    2 * nu L ≤ 2 * Nat.log 2 (rho L) ∧
    (∀ S : Set E, cutOrder (modTwo L) S ≤ cutOrder L S ∧
        cutOrder L S ≤ cutOrder (modTwo L) S + 2 * nu L) ∧
    branchWidth (modTwo L) ≤ branchWidth L ∧
    branchWidth L ≤ branchWidth (modTwo L) + 2 * nu L

/-- Proposition 3.3. No rational lift hypothesis. -/
def LinearDistance : Prop :=
  ∀ {E : Type} [Fintype E] (U : Submodule (ZMod 2) (E → ZMod 2)),
    regularDistance U ≤ 2 * nonregularity U * branchWidth U ∧
    regularCost U ≤ 4 * nonregularity U * branchWidth U

end GroupOptimization.GeneralDeltaIP.Paper.S3

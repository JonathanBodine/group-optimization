import GeneralDeltaChallenges.Cost
import Mathlib.Data.Nat.Log

/-! # Minimum obstructions to bounded regular distance

The minimum-size step of c9bda9ed600fb6d0 chooses the least cap with
unbounded distance. At each cost threshold it minimizes the label count
over spaces on arbitrary finite label types.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Minimum

open Binary Cap Saturation

/-- Fewest labels among spaces with cap at most `D` and cost at least `j`. -/
def Minimal (D j : ℕ) {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)) : Prop :=
  rho L ≤ D ∧ j ≤ regularCost (modTwo L) ∧
  ∀ {κ : Type} [Fintype κ] (M : Submodule ℚ (κ → ℚ)), rho M ≤ D →
    j ≤ regularCost (modTwo M) → Fintype.card ι ≤ Fintype.card κ

/-- Both reductions commute with the cut operations. One shore retains
the full cap in both operations, the other has two regular reductions. -/
def Cut (D : ℕ) {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)) (X : Set ι)
    [Fintype X] [Fintype ↥(Xᶜ : Set ι)] : Prop :=
  cutOrder (modTwo L) X = cutOrder L X ∧
  project (modTwo L) X = modTwo (project L X) ∧
  sectionSpace (modTwo L) X = modTwo (sectionSpace L X) ∧
  project (modTwo L) Xᶜ = modTwo (project L Xᶜ) ∧
  sectionSpace (modTwo L) Xᶜ = modTwo (sectionSpace L Xᶜ) ∧
  ((rho (project L X) = D ∧ rho (sectionSpace L X) = D ∧
    rho (project L Xᶜ) = 1 ∧ rho (sectionSpace L Xᶜ) = 1 ∧
    Regular (project (modTwo L) Xᶜ) ∧ Regular (sectionSpace (modTwo L) Xᶜ)) ∨
   (rho (project L Xᶜ) = D ∧ rho (sectionSpace L Xᶜ) = D ∧
    rho (project L X) = 1 ∧ rho (sectionSpace L X) = 1 ∧
    Regular (project (modTwo L) X) ∧ Regular (sectionSpace (modTwo L) X)))

/-- A uniform distance bound on minimum witnesses alone suffices. -/
def MinimumTest : Prop :=
  ∀ D : ℕ, BoundedDistanceAt D ↔ ∃ a : ℕ, ∀ (j : ℕ) {ι : Type} [Fintype ι]
    (L : Submodule ℚ (ι → ℚ)), Minimal D j L → d₂ L ≤ a

/-- At every fixed width, all sufficiently costly minimum witnesses have
the full cap and exact reductions across every low binary cut. -/
def Obstructions : Prop :=
  ¬ BoundedDistance →
  ∃ D A : ℕ, 2 ≤ D ∧ ¬ BoundedDistanceAt D ∧
    (∀ d : ℕ, 1 ≤ d → d < D → BoundedDistanceAt d) ∧
    (∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)), rho L < D → d₂ L ≤ A) ∧
    (∀ j : ℕ, ∃ (ι : Type) (_ : Fintype ι) (L : Submodule ℚ (ι → ℚ)), Minimal D j L) ∧
    (∀ (w j : ℕ) {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)),
      Minimal D j L → 2 * (2 * A + w + 2 * Nat.log 2 D) < j →
      rho L = D ∧ ∀ (X : Set ι) [Fintype X] [Fintype ↥(Xᶜ : Set ι)],
        cutOrder (modTwo L) X ≤ w → Cut D L X)

end GroupOptimization.GeneralDeltaIP.Minimum

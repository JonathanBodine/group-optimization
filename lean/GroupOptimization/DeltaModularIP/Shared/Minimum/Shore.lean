import GroupOptimization.DeltaModularIP.Shared.Binary.LinearWidth
import GroupOptimization.DeltaModularIP.Shared.Triangular.Pairing
import Mathlib.Data.Nat.Log

/-! # Minimum obstructions to bounded regular distance

The minimum-size step chooses the least cap with
unbounded distance. At each cost threshold it minimizes the label count
over spaces on arbitrary finite label types.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Minimum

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

end GroupOptimization.DeltaModularIP.Shared.Minimum

/-! # Small shores in minimum counterexamples to bounded distance -/

namespace GroupOptimization.DeltaModularIP.Shared.Minimum

open Binary Cap Saturation Triangular

/-- The smaller shore is bounded in terms of the cut order. The same
function is to work on every member of the family and in either polarity. -/
def Controlled {ι : Type} (U : Submodule (ZMod 2) (ι → ZMod 2)) (g : ℕ → ℕ) : Prop :=
  ∀ X : Set ι, min (Nat.card X) (Nat.card ↥(Xᶜ : Set ι)) ≤ g (cutOrder U X)

end GroupOptimization.DeltaModularIP.Shared.Minimum

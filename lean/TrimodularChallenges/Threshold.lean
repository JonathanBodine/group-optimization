module

public import TrimodularChallenges.Prices

/-!
# Testing a threshold and recovering an optimizer (Lemmas 3.5 and Theorem 3.6)

The answer at a small trial parameter can be a false positive. A negative
answer can never discard a qualifying solution. Reaching the row count
also guarantees exactness, even below the absolute weight bound.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Circuits Matrix
open scoped Classical

variable {ι : Type} {n : ℕ} (X : UnitBox ι n)

def TrialAnswer (ℓ : Fin n → ℤ) (t : ℤ) (T : ℕ) (yes : Bool) : Prop :=
  ((∃ x, X.Qualifies ℓ t x) → yes = true) ∧
  (∀ R, WeightBoundAt R → (R ≤ T ∨ Nat.card ι ≤ T) → yes = true → ∃ x, X.Qualifies ℓ t x)

def LPQuery (ℓ : Fin n → ℤ) (t : ℤ) (u : Fin n → ℝ) : Prop :=
  X.Feasible u ∧ (t : ℝ) ≤ realVec ℓ ⬝ᵥ u

def hidden (ℓ : Fin n → ℤ) (t : ℤ) : Set (ι → ℝ) :=
  {s | ∃ x, X.Qualifies ℓ t x ∧ X.slack (realVec x) = s}

def Relaxed (ℓ : Fin n → ℤ) (t : ℤ) : Set (ι → ℝ) :=
  {s | ∃ x, X.LPQuery ℓ t x ∧ X.slack x = s}

def Optimum (ℓ : Fin n → ℤ) : Option (Fin n → ℤ) → Prop
  | none => ∀ x : Fin n → ℤ, ¬ X.Feasible (realVec x)
  | some x => X.Feasible (realVec x) ∧
    ∀ y : Fin n → ℤ, X.Feasible (realVec y) → ℓ ⬝ᵥ y ≤ ℓ ⬝ᵥ x

end GroupOptimization.TrimodularIP.UnitBox

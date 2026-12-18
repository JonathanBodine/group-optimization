module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.Minimizer

/-!
# Interval problems and their strongly polynomial solutions
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM GroupSFM.Machine IP Matrix

variable {p n : ℕ}

/-- The data of (1.2) with interval bounds on the rows, as in Theorem 13.1. -/
def rowInput (L : Labelling.{0} n) (c : Fractions n) (A : Matrix (Fin p) (Fin n) ℤ)
    (l' u' : Fin p → Option ℤ) : Value :=
  .pair L.input (.pair (Value.integerMatrix A) (.pair (.ends l') (.pair (.ends u') (.fractions c))))

/-- Theorem 13.1 inputs, adding the variable bounds to the row data. -/
def boxInput (L : Labelling.{0} n) (c : Fractions n) (A : Matrix (Fin p) (Fin n) ℤ)
    (l u : Fin n → Option ℤ) (l' u' : Fin p → Option ℤ) : Value :=
  .pair (rowInput L c A l' u') (.pair (.ends l) (.ends u))

/-- Minimize cᵀx under the two sets of intervals and the label equation of Theorem 13.1. -/
def BoxOptimum (L : Labelling.{0} n) (c : Fractions n) (A : Matrix (Fin p) (Fin n) ℤ)
    (l u : Fin n → Option ℤ) (l' u' : Fin p → Option ℤ) : Answer n → Prop :=
  Outcome (fun x ↦ (Within l' u' (A *ᵥ x) ∧ Within l u x) ∧ evaluate L.γ x = L.r)
    (fun z ↦ (Recedes l' u' (A *ᵥ z) ∧ Recedes l u z) ∧ evaluate L.γ z = 0) (evaluate c.val)

end GroupConstrainedIP

end GroupOptimization

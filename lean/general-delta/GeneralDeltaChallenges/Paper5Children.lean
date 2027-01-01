import Challenges.GroupConstrainedIP.Tables
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Algebra.Order.Monoid.WithTop

/-! # Lemma 5.9. The integer child table, with infinity for an empty fiber

The three distinguished columns are any injection into the column indices.
Cost and labels may even depend on the terminal coordinates, by additivity.
Extending by zero on those coordinates gives the paper's convention.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Matrix Finset ResiduePatterns
open scoped Classical

variable {G : Type} [AddCommGroup G] {n h : ℕ}

/-- Cyclic differences on three coordinates. -/
def trace3 (a : Triple) : Triple := fun i ↦ a (i+1) - a i

def level (τ : Fin 3 ↪ Fin n) (q : Triple) (b : Fin n → ℤ) : Fin n → ℤ := fun v ↦
  if h : ∃ i, τ i = v then q h.choose else b v

def fiber (T : Matrix (Fin h) (Fin n) ℤ) (τ : Fin 3 ↪ Fin n) (l u : Fin n → ℤ)
    (γ : (Fin n → ℤ) →+ G) (q : Triple) (r : G) : Finset (Fin n → ℤ) :=
  (Icc (level τ q l) (level τ q u)).filter (fun x ↦ T *ᵥ x = 0 ∧ γ x = r)

def child (T : Matrix (Fin h) (Fin n) ℤ) (τ : Fin 3 ↪ Fin n) (l u c : Fin n → ℤ)
    (γ : (Fin n → ℤ) →+ G) (q : Triple) (r : G) : WithTop ℤ :=
  (fiber T τ l u γ q r).inf (fun x ↦ ↑(c ⬝ᵥ x))

def ZeroTrace (T : Matrix (Fin h) (Fin n) ℤ) (τ : Fin 3 ↪ Fin n) :=
  ∀ x, T *ᵥ x = 0 → (x ∘ τ) ∈ W

/-- Exhibiting a split of the total label is the upper bound on the minimum
over all splits, also when the group is infinite and either side is infeasible. -/
def ChildConvolution : Prop :=
  ∀ {G : Type} [AddCommGroup G] {n h : ℕ} (T : Matrix (Fin h) (Fin n) ℤ)
    (τ : Fin 3 ↪ Fin n) (l u c : Fin n → ℤ) (γ : (Fin n → ℤ) →+ G),
    T.IsTotallyUnimodular → ZeroTrace T τ →
    ∀ (a b : Triple) (r s : G), ∃ r' s', r' + s' = r + s ∧
      child T τ l u c γ (trace3 (a ⊓ b)) r' + child T τ l u c γ (trace3 (a ⊔ b)) s' ≤
        child T τ l u c γ (trace3 a) r + child T τ l u c γ (trace3 b) s

end GroupOptimization.GeneralDeltaIP.Paper.S5

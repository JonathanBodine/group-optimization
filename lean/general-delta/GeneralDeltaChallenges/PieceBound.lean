import GeneralDeltaChallenges.PositivePacking

/-! # The unary and degree bounds for balanced incidence pieces -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

variable {I V : Type} [Fintype I] [Fintype V]

def Limited (w : I → V → ℤ) (c : ℕ) : Prop :=
  ∀ A : Finset (Finset I), (∀ X ∈ A, X.Nonempty ∧ ∑ i ∈ X, w i = 0) →
    (∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → Disjoint X Y) → A.card ≤ c

def mass (x : V → ℤ) : ℤ := ∑ v, |x v|

def PieceBound : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] (w : I → V → ℤ) (c : ℕ),
    (∀ i, mass (w i) ≤ 2) → ∑ i, w i = 0 → Limited w c →
      (∑ i, (2 - mass (w i)) ≤ 2 * (c : ℤ)) ∧
        ∀ v, ∑ i, |w i v| ≤ 6 * (c : ℤ)

end GroupOptimization.GeneralDeltaIP.Flow

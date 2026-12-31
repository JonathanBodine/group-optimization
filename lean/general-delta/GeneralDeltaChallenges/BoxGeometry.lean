import GeneralDeltaChallenges.SignedBox

/-! # Feasible directions and uniqueness on the half-grid -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

namespace Box

open Clause (Literal)

variable {V : Type}

def tangent (C : System V) (d : Literal V → ℤ) (z v : V → ℚ) :=
  (∀ i, atLit z i = (C.upper i : ℚ) → atLit v i ≤ 0) ∧
  (∀ i j, edge C i j → atLit z i + atLit z j = (C.bound i j : ℚ) →
    atLit v i + atLit v j ≤ 0) ∧
  ∀ i, 2 * atLit z i = (d i : ℚ) → atLit v i ≤ 0

def Nonpositive : Prop :=
  ∀ {V : Type} [Fintype V] (C : System V) (d : Literal V → ℤ) (w : V → ℤ)
    (z v : V → ℚ), best C d w z → tangent C d z v → profit w v ≤ 0

def HalfGrid : Prop :=
  ∀ {n : ℕ} (C : System (Fin n)) (d : Literal (Fin n) → ℤ) (w : Fin n → ℤ)
    (z : Fin n → ℚ), separates C.k w → best C d w z →
    ∃ t : Fin n → ℤ, restricts C.k t ∧ z = grid t

def Unique : Prop :=
  ∀ {n : ℕ} (C : System (Fin n)) (d : Literal (Fin n) → ℤ) (w : Fin n → ℤ)
    (z y : Fin n → ℚ), separates C.k w → best C d w z → best C d w y → z = y

end Box

end GroupOptimization.GeneralDeltaIP.Stable

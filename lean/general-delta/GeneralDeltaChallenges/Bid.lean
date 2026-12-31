import GeneralDeltaChallenges.StableAlternative

/-! # Choosing prices by one linear program per membership guess -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

namespace Bid

abbrev Col (V : Type) := V ⊕ Unit
abbrev Row (V : Type) (m : ℕ) := V ⊕ V ⊕ Fin m
abbrev Solution (V : Type) (m : ℕ) := FiniteLP.Witness (Row V m) (Col V)

variable {V : Type} [DecidableEq V] {m : ℕ}

def entries (S : Fin m → Finset V) : Row V m → Col V → ℤ
  | .inl i, .inl k => if i = k then 1 else 0
  | .inl _, .inr _ => 0
  | .inr (.inl i), .inl k => if i = k then -1 else 0
  | .inr (.inl _), .inr _ => 0
  | .inr (.inr j), .inl k => if k ∈ S j then 1 else 0
  | .inr (.inr _), .inr _ => -1

def width (P : Finset V) (W : ℤ) (i : V) := if i ∈ P then 2*W else 0

/-- Maximize the guessed linear gain minus three times an upper bound on
ordinary stable-set profit. The final column holds this upper bound. -/
def model (w : V → ℤ) (W : ℤ) (P : Finset V) (c : V → ℤ)
    (S : Fin m → Finset V) : FiniteLP.Problem (Row V m) (Col V) where
  A := Matrix.of (entries S)
  b := Sum.elim (width P W) (Sum.elim (width P W) (fun j ↦ -(∑ i ∈ S j, w i)))
  c := Sum.elim c (fun _ ↦ -3)

def shift (Z : Solution V m) (i : V) := Z.x (.inl i)

def height (Z : Solution V m) := Z.x (.inr ())

def adjust (w : V → ℤ) (Z : Solution V m) : V → ℤ := (Z.p : ℤ) • w + shift Z

variable [Fintype V]

structure Bound (w : V → ℤ) (W : ℤ) (P : Finset V) (c : V → ℤ)
    (S : Fin m → Finset V) (Z : Solution V m) : Prop where
  pos : 0 < Z.p
  off : ∀ i, i ∉ P → shift Z i = 0
  above : ∀ j, (∑ i ∈ S j, adjust w Z i) ≤ height Z
  best : ∀ p : V → ℤ, priced P W p → ∀ k : ℤ, (∀ j, (∑ i ∈ S j, (w+p) i) ≤ k) →
    (Z.p : ℤ) * ((∑ i, c i * p i) - 3*k) ≤ (∑ i, c i * shift Z i) - 3*height Z

def PriceProgram : Prop :=
  ∀ {V : Type} [DecidableEq V] [Fintype V] {m : ℕ}
    (w : V → ℤ) (W : ℤ) (P : Finset V) (c : V → ℤ) (S : Fin m → Finset V),
    0 ≤ W → 0 < m → (model w W P c S).Ok ∧ (model w W P c S).Small 1

def PriceBound : Prop :=
  ∀ {V : Type} [DecidableEq V] [Fintype V] {m : ℕ}
    (w : V → ℤ) (W : ℤ) (P : Finset V) (c : V → ℤ) (S : Fin m → Finset V)
    (Z : Solution V m), (model w W P c S).Cert Z → Bound w W P c S Z

end Bid

end GroupOptimization.GeneralDeltaIP.Stable

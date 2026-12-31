import GeneralDeltaChallenges.Market

/-! # Closed flips around a labelled optimum -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

variable {V H : Type} [DecidableEq V] [AddCommGroup H]

def wins (G : Graph V) (A : Finset V) (w : V → ℤ) (l : V → H) (Y : Finset V) :=
  Y ⊆ A ∧ Independent G Y ∧ ∀ S ⊆ A, Independent G S →
    (∑ i ∈ S, l i) = (∑ i ∈ Y, l i) → (∑ i ∈ S, w i) ≤ ∑ i ∈ Y, w i

def flip (Y D : Finset V) := (Y \ D) ∪ (D \ Y)

def signed {T : Type} [Neg T] (Y : Finset V) (w : V → T) (i : V) :=
  if i ∈ Y then -w i else w i

def closed (G : Graph V) (A Y D : Finset V) :=
  D ⊆ A ∧ ∀ i ∈ D, i ∉ Y → ∀ j ∈ Y, G.adj i j → j ∈ D

def market (G : Graph V) (A : Finset V) (w : V → ℤ) (Y : Finset V) : Market V where
  C := closed G A Y
  F D := D ⊆ A ∧ Independent G (flip Y D)
  g := signed Y w

def mid (Y D : Finset V) (i : V) : ℚ :=
  if i ∈ D then 1/2 else if i ∈ Y then 1 else 0

variable [Fintype V]

def budget (w : V → ℤ) := ∑ i, |w i|

def FlipRules : Prop :=
  ∀ {V H : Type} [DecidableEq V] [Fintype V] [AddCommGroup H] [Fintype H]
    (g : ℕ) (G : Graph V) (A : Finset V) (w : V → ℤ) (l : V → H) (Y : Finset V),
    Fintype.card H ≤ g → wins G A w l Y →
    (market G A w Y).Rules (12*g+1) (budget w)

def Halfway : Prop :=
  ∀ {V : Type} [DecidableEq V] [Fintype V] (G : Graph V) (A : Finset V)
    (w : V → ℤ) (Y D : Finset V), Y ⊆ A → Independent G Y → closed G A Y D →
    Relax.Feasible G A (mid Y D) ∧
    2 * (Relax.profit w (mid Y D) - ((∑ i ∈ Y, w i : ℤ) : ℚ)) =
      ((market G A w Y).gain D : ℚ)

end GroupOptimization.GeneralDeltaIP.Stable

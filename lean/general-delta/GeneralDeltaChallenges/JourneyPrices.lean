import GeneralDeltaChallenges.Journey

/-! # Integer potentials controlling returns to free edges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Journey

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open DirectedPaths WallGraph Traversal

variable {E V F I J K M X : Type} {d h m n t k l r b : ℕ}

def fare (H : V → V → Prop) (x y : V) : ℤ := if x = y ∨ H x y then 0 else 1

def cost (H : V → V → Prop) (T : Finset V) (x y : V) : ℤ :=
  if x ∈ T then 0 else fare H x y

structure Prices (D : Digraph V) (S T : Finset V) (H : V → V → Prop)
    (σ : V → V) (a b : V → ℤ) : Prop where
  bij : Bijective σ
  ok : ∀ x, allowed D S T x (σ x)
  bound : ∀ x y, allowed D S T x y → a y - b x ≤ cost H T x y
  tight : ∀ x, a (σ x) - b x = cost H T x (σ x)

def Price : Prop :=
  ∀ {V : Type} [Fintype V] (D : Digraph V) (S T : Finset V) (H : V → V → Prop),
    (∃ τ : V → V, Bijective τ ∧ ∀ x, allowed D S T x (τ x)) →
    ∃ σ a b, Prices D S T H σ a b

def KeepPrice : Prop :=
  ∀ {V : Type} [Fintype V] {D : Digraph V} {S T : Finset V} {H : V → V → Prop}
    {σ τ : V → V} {a b : V → ℤ}, Prices D S T H σ a b → Bijective τ →
    (∀ x, allowed D S T x (τ x)) → (∀ x, cost H T x (τ x) ≤ cost H T x (σ x)) →
    Prices D S T H τ a b

end GroupOptimization.GeneralDeltaIP.Journey

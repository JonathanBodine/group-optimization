import GeneralDeltaChallenges.BrickWidth

/-! # Independent tests on disjoint brick boundaries -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Brick

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block

variable {E I J V C : Type} {U : Space E} {X Y S : Set E} {m n k d w : ℕ}
    {p : I → Set E} {b : Fin m × Fin n → Set E}

def Detects [Fintype E] (U : Space E) (b : J → Set E) (c : J → C) :=
  ∀ S, ∀ j ∈ mixed b S, ∃ z ∈ dual U, support z ⊆ b j ∧
    ∃ x ∈ U, z ⬝ᵥ S.indicator x = 1 ∧
      ∀ l, c l = c j → l ≠ j → ∀ e ∈ b l, x e = 0

def Bound : Prop :=
  ∀ {E J C : Type} [Fintype E] [Fintype J] [Fintype C]
    (U : Space E) (b : J → Set E) (c : J → C), Detects U b c →
    ∀ S, (mixed b S).ncard ≤ Nat.card C * cutOrder U S

def limit (w c d : ℕ) := (c*w)*(c*w)*d

def Tangled : Prop :=
  ∀ {E I C : Type} [Fintype E] [Fintype I] [Fintype C]
    (U : Space E) (m n d w : ℕ) (p : I → Set E) (b : Fin m × Fin n → Set E)
    (c : Fin m × Fin n → C), ArrayOn b → Paths p b d → Detects U b c →
    Nat.card C*w < m → Nat.card C*w < n →
    1 ≤ limit w (Nat.card C) d → 3 * limit w (Nat.card C) d < Nat.card I →
      Flag.Tangle U w (Small p (limit w (Nat.card C) d)) ∧ w < branchWidth U

end GroupOptimization.GeneralDeltaIP.Brick

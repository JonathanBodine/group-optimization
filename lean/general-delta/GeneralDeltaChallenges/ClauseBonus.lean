import GeneralDeltaChallenges.BinaryClauses

/-! # Encoding full signed bits by rewards for complementary choices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

namespace Clause

variable {V : Type} [Fintype V] {H : Type} [AddCommGroup H]

def extra (w : V → ℤ) := budget w + 1

def reward (w : V → ℤ) : Point V → ℤ
  | .inl i => w i + (Fintype.card (Literal V) : ℤ) * extra w
  | .inr _ => extra w

def label (l : V → H) : Point V → H
  | .inl i => l i
  | .inr _ => 0

def value (w : V → H) (b : V → Bool) := ∑ i, if b i then w i else 0

def Bonus : Prop :=
  ∀ {V H : Type} [Fintype V] [AddCommGroup H] (C : System V) (w : V → ℤ) (l : V → H)
    (S : Finset (Point V)), Independent (graph C) S →
    (∑ x ∈ S, label l x) = value l (read S) ∧
    (Complete S → S = select (read S)) ∧
    (∀ b, (∑ x ∈ select b, reward w x) ≤ (∑ x ∈ S, reward w x) →
      Complete S ∧ value w b ≤ value w (read S))

end Clause

end GroupOptimization.GeneralDeltaIP.Stable

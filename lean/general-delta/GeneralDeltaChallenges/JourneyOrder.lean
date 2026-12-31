import GeneralDeltaChallenges.JourneyNest

/-! # Visits to well separated rings occur in order -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Journey

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open DirectedPaths WallGraph Traversal

variable {E V F I J K M X : Type} {d h m n t k l r b : ℕ}

def Paid : Prop :=
  ∀ {E V I : Type} {k : ℕ} {a b : E → V} {p : I → V}
    {Y : Set V} {R : Fin k → Set V} {Q : Family a b p Y} {u v : V → ℤ},
    Nest a b p Y R → Heights Q (same R) u v → ∀ i j, ∀ x,
    ∀ l r : Fin ((Q.line x).n+1), l ≤ r → (Q.line x).pos l ∈ R i →
    (Q.line x).pos r ∈ R j → i ≠ j → u ((Q.line x).pos l) < u ((Q.line x).pos r)

def Return : Prop :=
  ∀ {E V I : Type} {k : ℕ} {a b : E → V} {p : I → V}
    {Y : Set V} {R : Fin k → Set V} {Q : Family a b p Y} {u v : V → ℤ},
    Nest a b p Y R → Heights Q (same R) u v → ∀ i j, ∀ x,
    ∀ l r : Fin ((Q.line x).n+1), l ≤ r → (Q.line x).pos l ∈ R j →
    (Q.line x).pos r ∈ R i →
    ∀ z, i < z → z < j → straddles (R z) u v (u ((Q.line x).pos l))

def Proper {a b : E → V} {p : I → V} {Y : Set V} (Q : Family a b p Y)
    (R : Fin k → Set V) :=
  ∀ i j, i < j → ∀ x, ∀ l r : Fin ((Q.line x).n+1),
    (Q.line x).pos l ∈ R i → (Q.line x).pos r ∈ R j → l < r

def Ordered : Prop :=
  ∀ {E V : Type} [Fintype V] {k d t : ℕ} (a b : E → V) (p : Fin d → V)
    (Y : Set V) (R : Fin k → Set V), Nest a b p Y R → Paths a b p Y →
    (d+2)*t ≤ k →
    ∃ (Q : Family a b p Y) (s : Fin t ↪o Fin k), Proper Q (R ∘ s)

end GroupOptimization.GeneralDeltaIP.Journey

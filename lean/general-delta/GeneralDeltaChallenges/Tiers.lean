import GeneralDeltaChallenges.CarvePage
import GeneralDeltaChallenges.RingsRoute

/-! # Heights for a nested family of separators -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Tiers

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces Carve Scenery

variable {E V F I J : Type} {m n k l h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {A B Z : Set V} {f : V → ℕ}

structure Chain (P : Set V) (R A : ℕ → Set V) (l : ℕ) : Prop where
  apart : ∀ i, 0 < i → i ≤ l → Disjoint (R i) (A i)
  start : ∀ i, 0 < i → i ≤ l → Disjoint P (R i ∪ A i)
  before : ∀ i j, 0 < i → i < j → j ≤ l → R j ∪ A j ⊆ A i

structure Height (P : Set V) (R A : ℕ → Set V) (l : ℕ) (f : V → ℕ) : Prop where
  start : ∀ v ∈ P, f v = 0
  bound : ∀ v, f v ≤ 2*l+1
  equal : ∀ i, 0 < i → i ≤ l → Rings.ring f i = R i
  after : ∀ i, 0 < i → i ≤ l → ∀ v, 2*i < f v ↔ v ∈ A i

def Assign : Prop :=
  ∀ {V : Type} {P : Set V} {R A : ℕ → Set V} {l : ℕ}, Chain P R A l →
    ∃ f, Height P R A l f

end GroupOptimization.GeneralDeltaIP.Tiers

import GeneralDeltaChallenges.Rectangle

/-! # Positioning a subarray with an exterior contact -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rectangle

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular Carve Rooms Sectors

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D S T Z : Set V} {P : ℕ → ℕ → Set V} {Q : Fin 4 → Set V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}
  {z : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F}

def shift (P : ℕ → ℕ → Set V) (x y i j : ℕ) := P (x+i) (y+j)

def Anchor (a b : E → V) (H : Set E) (B : Set V) (P : ℕ → ℕ → Set V) (n : ℕ) :=
  ∃ S, Tied a b H S ∧ (S ∩ B).Nonempty ∧ (S ∩ area P n).Nonempty ∧
    Disjoint S (middle P 0 0 n n)

def First : Prop :=
  ∀ {E V : Type} {a b : E → V} {H : Set E} {B Z A : Set V},
    Rural.Feeds a b H Z B → Disjoint A B → A ⊆ Z → A.Nonempty →
    ∃ S, Tied a b H S ∧ (S ∩ B).Nonempty ∧ Disjoint S A ∧
      ∃ w ∈ A, ∃ s ∈ S, Adj a b H s w

def Move : Prop :=
  ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V},
    Layout a b H P n → ∀ x y k, x+k ≤ n → y+k ≤ n →
    Layout a b H (shift P x y) k ∧ area (shift P x y) k = rect P x y (x+k) (y+k)

def Narrow : Prop :=
  ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V},
    Layout a b H P n → ∀ (B Z : Set V) (k : ℕ), 2*k+2 ≤ n → Rural.Feeds a b H Z B →
    Disjoint (area P n) B → area P n ⊆ Z →
    ∃ x, x+k ≤ n ∧ Anchor a b H B (shift P x 0) k

end GroupOptimization.GeneralDeltaIP.Rectangle

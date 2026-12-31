import GeneralDeltaChallenges.RectangleBelow

/-! # Packing enough nested cycles and two square models -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rectangle

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular Carve Rooms Sectors

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D S T Z : Set V} {P : ℕ → ℕ → Set V} {Q : Fin 4 → Set V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}
  {z : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F}

def size (N k : ℕ) := 2*k + 4*N + 12

def Supply : Prop :=
  ∀ {E V F : Type} [Fintype E] {m k N : ℕ} {a b : E → V} {H : Set E}
    {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {Z : Set V} {P : ℕ → ℕ → Set V},
    ArrayData a b H p c d q Z P (size N k) →
    ∃ R A, Tiers.Stack a b H p c d q R A (2*N+1) ∧
      Tiers.Square a b H (A (2*N+2)) k ∧
      Tiers.Square a b H (A (2*N+2) ∪ R (2*N+2))ᶜ k

def Locate : Prop :=
  ∀ {E V F : Type} [Fintype E] {m k n : ℕ} {a b : E → V} {H : Set E}
    {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {Z : Set V} {P : ℕ → ℕ → Set V},
    Layout a b H P n → vertices a b H ⊆ Z → Rural.Feeds a b H Z (Set.range p) →
    area P n ⊆ Z → Disjoint (area P n) (Set.range p) → Faces.Witness a b H p c d q →
    2*k+2 ≤ n → ∃ x, x+k ≤ n ∧ ArrayData a b H p c d q Z (shift P x 0) k

def Feed : Prop :=
  ∀ {E V : Type} [Fintype V] {a b : E → V} {H : Set E} {Z B : Set V},
    Torso.Four a b H Z B → Rural.Feeds a b H Z B

end GroupOptimization.GeneralDeltaIP.Rectangle

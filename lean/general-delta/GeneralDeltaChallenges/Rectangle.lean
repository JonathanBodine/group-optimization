import GeneralDeltaChallenges.SectorsSplit

/-! # Perimeter sectors of a grid rectangle -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rectangle

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular Carve Rooms Sectors

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D S T Z : Set V} {P : ℕ → ℕ → Set V} {Q : Fin 4 → Set V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}
  {z : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F}

def Fits (n x y u v : ℕ) :=
  0 < x ∧ 0 < y ∧ x+2 ≤ u ∧ y+2 ≤ v ∧ u < n ∧ v < n

def middle (P : ℕ → ℕ → Set V) (x y u v : ℕ) :=
  rect P (x+1) (y+1) (u-1) (v-1)

def outer (P : ℕ → ℕ → Set V) (n x y u v : ℕ) :=
  area P n \ rect P x y u v

def border (P : ℕ → ℕ → Set V) (x y u v : ℕ) :=
  rect P x y u v \ middle P x y u v

def sides (P : ℕ → ℕ → Set V) (x y u v : ℕ) :=
  ![rect P x y u y, rect P u (y+1) u (v-1), rect P x v u v, rect P x (y+1) x (v-1)]

def Outside : Prop :=
  ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V},
    Layout a b H P n → ∀ {x y u v}, Fits n x y u v → Tied a b H (outer P n x y u v)

def Sides : Prop :=
  ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V},
    Layout a b H P n → ∀ {x y u v}, Fits n x y u v →
      Frame a b H (sides P x y u v) ∧ (⋃ i, sides P x y u v i) = border P x y u v

def Opposite : Prop :=
  ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V},
    Layout a b H P n → ∀ {x y u v}, Fits n x y u v →
    Sectors.Opposite a b H (sides P x y u v) (middle P x y u v) (outer P n x y u v)

end GroupOptimization.GeneralDeltaIP.Rectangle

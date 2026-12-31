import GeneralDeltaChallenges.RectangleSupply

/-! # Restricting a disk around a clean subarray -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rectangle

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular Carve Rooms Sectors

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D S T Z : Set V} {P : ℕ → ℕ → Set V} {Q : Fin 4 → Set V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}
  {z : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F}

def Transport : Prop :=
  ∀ {E I V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V}
    {l r : I → V} {L : Set I} {A U : Set V},
    Layout a b H P n → area P n ⊆ A → A ⊆ U → Torso.Agrees l r L U a b H →
    Layout l r (fringe l r L A) P n

def Enter : Prop :=
  ∀ {E I V : Type} {a b : E → V} {H : Set E} {l r : I → V} {L : Set I} {A U R : Set V},
    A ⊆ U → Torso.Agrees l r L U a b H → Tied a b H (A ∪ R) → R.Nonempty →
    Rural.Feeds l r (fringe l r L A) (A ∪ R) R

def roomSize (N k : ℕ) := 2 * size N k + 2

def Clean : Prop :=
  ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] [Nonempty F] {m k N r : ℕ} {a b : E → V} {H : Set E}
    {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {Z : Set V} {P : ℕ → ℕ → Set V}
    {U R A : Set V} {x y u v : ℕ},
    ArrayData a b H p c d q Z P r →
    Window a b H p c d q Z P r x y u v R A → A ⊆ U →
    x + roomSize N k + 2 ≤ u → y + roomSize N k + 2 ≤ v → Torso.Disk a b H U N k

end GroupOptimization.GeneralDeltaIP.Rectangle

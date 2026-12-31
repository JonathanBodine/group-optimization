import GeneralDeltaChallenges.RectangleWindow

/-! # Containment and disjointness of the chosen disks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rectangle

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular Carve Rooms Sectors

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D S T Z : Set V} {P : ℕ → ℕ → Set V} {Q : Fin 4 → Set V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}
  {z : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F}

def beneath (x y u v w z r s : ℕ) := x < w ∧ y < z ∧ r < u ∧ s < v

def apart (x y u v w z r s : ℕ) := u < w ∨ v < z ∨ r < x ∨ s < y

def Below : Prop :=
  ∀ {E V F : Type} {m k : ℕ} {a b : E → V} {H : Set E}
    {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {Z : Set V} {P : ℕ → ℕ → Set V}
    {x y u v w j r s : ℕ} {R A T B : Set V},
    Layout a b H P k → Window a b H p c d q Z P k x y u v R A →
    Window a b H p c d q Z P k w j r s T B →
    beneath x y u v w j r s → T ∪ B ⊆ A

def Apart : Prop :=
  ∀ {E V F : Type} {m k : ℕ} {a b : E → V} {H : Set E}
    {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {Z : Set V} {P : ℕ → ℕ → Set V}
    {x y u v w j r s : ℕ} {R A T B : Set V},
    Layout a b H P k → Window a b H p c d q Z P k x y u v R A →
    Window a b H p c d q Z P k w j r s T B →
    apart x y u v w j r s → Disjoint (A ∪ R) (B ∪ T)

end GroupOptimization.GeneralDeltaIP.Rectangle

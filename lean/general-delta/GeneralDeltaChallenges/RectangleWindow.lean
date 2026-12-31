import GeneralDeltaChallenges.RectangleAnchor

/-! # The cycle and its chosen side for every inner rectangle -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rectangle

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular Carve Rooms Sectors

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D S T Z : Set V} {P : ℕ → ℕ → Set V} {Q : Fin 4 → Set V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}
  {z : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F}

structure ArrayData [Fintype E] (a b : E → V) (H : Set E) (p : Fin (m+1) → V)
    (c d : E → F) (q : Fin (m+1) → F) (Z : Set V) (P : ℕ → ℕ → Set V) (k : ℕ) : Prop where
  layout : Layout a b H P k
  ends : vertices a b H ⊆ Z
  feeds : Rural.Feeds a b H Z (Set.range p)
  sub : area P k ⊆ Z
  dis : Disjoint (area P k) (Set.range p)
  anchor : Anchor a b H (Set.range p) P k
  disk : Faces.Witness a b H p c d q

structure Window (a b : E → V) (H : Set E) (p : Fin (m+1) → V)
    (c d : E → F) (q : Fin (m+1) → F) (Z : Set V) (P : ℕ → ℕ → Set V) (k : ℕ)
    (x y u v : ℕ) (R A : Set V) : Prop where
  fits : Fits k x y u v
  body : R ⊆ border P x y u v
  inner : middle P x y u v ⊆ A
  aside : Disjoint (outer P k x y u v) (A ∪ R)
  sub : A ⊆ Z
  page : ∃ (n : ℕ) (z : Fin (n+1) → V) (e : Fin (n+1) → E) (t : Bits F),
    Set.range z = R ∧ Page a b H p c d q z e t A
  tied : Tied a b H (A ∪ R)

def Find : Prop :=
  ∀ {E V F : Type} [Fintype E] {m k : ℕ} {a b : E → V} {H : Set E}
    {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {Z : Set V} {P : ℕ → ℕ → Set V},
    ArrayData a b H p c d q Z P k → ∀ {x y u v}, Fits k x y u v →
    ∃ R A, Window a b H p c d q Z P k x y u v R A

end GroupOptimization.GeneralDeltaIP.Rectangle

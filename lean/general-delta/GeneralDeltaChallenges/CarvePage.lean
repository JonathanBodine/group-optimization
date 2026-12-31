import GeneralDeltaChallenges.CarveHide

/-! # Choosing the interior and comparing nested cycles -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Carve

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces

variable {E V F I J : Type} {m n k h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin m → V} {q : Fin m → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {u : ZMod 2}

structure Page (a b : E → V) (H : Set E) (p : Fin m → V) (c d : E → F)
    (q : Fin m → F) (y : Fin (n+1) → V) (e : Fin (n+1) → E)
    (t : Bits F) (A : Set V) : Prop where
  row : Loop a b H y e
  sep : Disjoint (Set.range p) (Set.range y)
  col : Color c d H q e t
  reg : Region a b H y c d t 1 A
  base : Disjoint (Set.range p) A

def Choose : Prop :=
  ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
    {p : Fin m → V} {c d : E → F} {q : Fin m → F} {y : Fin (n+1) → V}
    {e : Fin (n+1) → E} {Z : Set V}, Witness a b H p c d q → vertices a b H ⊆ Z →
    Loop a b H y e → Disjoint (Set.range p) (Set.range y) →
    ∃ t A, Page a b H p c d q y e t A ∧ A ⊆ Z

def Connected : Prop :=
  ∀ {E V F : Type} {m n : ℕ} {a b : E → V} {H : Set E}
    {p : Fin m → V} {c d : E → F} {q : Fin m → F} {y : Fin (n+1) → V}
    {e : Fin (n+1) → E} {t : Bits F} {A Z : Set V}, Page a b H p c d q y e t A →
    A ⊆ Z → Rural.Feeds a b H Z (Set.range p) → Tied a b H (closed y A)

def Nested : Prop :=
  ∀ {E V F : Type} {m n k : ℕ} {a b : E → V} {H : Set E}
    {p : Fin m → V} {c d : E → F} {q : Fin m → F} {y : Fin (n+1) → V}
    {e : Fin (n+1) → E} {t : Bits F} {A B : Set V} {v : Fin (k+1) → V}
    {g : Fin (k+1) → E} {s : Bits F}, Page a b H p c d q y e t A →
    Page a b H p c d q v g s B → Tied a b H (closed v B) →
    Set.range v ⊆ A → Disjoint (Set.range y) B →
    closed v B ⊆ A ∧ Surface.Seam c d (side c d H s 0) q (lip c d s g 0) (Set.range e)

end GroupOptimization.GeneralDeltaIP.Carve

import GeneralDeltaChallenges.Sectors

/-! # Opposite contacts force different sides -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Sectors

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular Carve Rooms

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D S T Z : Set V} {P : ℕ → ℕ → Set V} {Q : Fin 4 → Set V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}
  {z : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F}

def half (c d : E → F) (H : Set E) (t : Bits F) (e : Fin (n+1) → E) (u : ZMod 2) :=
  side c d H t u ∪ Set.range e

def Trim : Prop :=
  ∀ {E V F : Type} {m n : ℕ} {a b : E → V} {H : Set E}
    {c d : E → F} {q : Fin m → F} {z : Fin (n+1) → V} {e : Fin (n+1) → E}
    {t : Bits F} {u : ZMod 2} {A S : Set V},
    Loop a b H z e → Color c d H q e t → Region a b H z c d t u A →
    Tied a b H S → Tied a b (Set.range e) (S ∩ Set.range z) →
    (S ∩ Set.range z).Nonempty → Tied a b (half c d H t e u) (S ∩ closed z A)

structure Opposite (a b : E → V) (H : Set E) (Q : Fin 4 → Set V) (I O : Set V) : Prop where
  inner : Tied a b H I
  outer : Tied a b H O
  apart : Disjoint I O
  outI : Disjoint I (⋃ i, Q i)
  outO : Disjoint O (⋃ i, Q i)
  north : touch a b H I (Q 0)
  east : touch a b H O (Q 1)
  south : touch a b H I (Q 2)
  west : touch a b H O (Q 3)

def Same : Prop :=
  ∀ {E V F : Type} {m n : ℕ} {a b : E → V} {H : Set E}
    {c d : E → F} {q : Fin (m+1) → F} {z : Fin (n+1) → V}
    {e : Fin (n+1) → E} {t : Bits F} {A : Set V} {Q : Fin 4 → Set V} {I O : Set V},
    ∀ u, Color c d H q e t → Region a b H z c d t u A →
    PairRepair.DiskOrder a b (half c d H t e u) z → Frame a b H Q →
    Circuit a b H Q z e → Opposite a b H Q I O → I ⊆ A → O ⊆ A → False

def Split : Prop :=
  ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
    {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {z : Fin (n+1) → V}
    {e : Fin (n+1) → E} {t : Bits F} {A : Set V} {Q : Fin 4 → Set V} {I O : Set V},
    Faces.Witness a b H p c d q → Page a b H p c d q z e t A →
    Frame a b H Q → Circuit a b H Q z e → Opposite a b H Q I O →
    (I ⊆ A ∧ Disjoint O (closed z A)) ∨ (O ⊆ A ∧ Disjoint I (closed z A))

end GroupOptimization.GeneralDeltaIP.Sectors

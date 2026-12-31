import GeneralDeltaChallenges.RoomsPaired

/-! # A cycle through four connected sectors -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Sectors

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular Carve Rooms

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D S T Z : Set V} {P : ℕ → ℕ → Set V} {Q : Fin 4 → Set V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}
  {z : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F}

structure Frame (a b : E → V) (H : Set E) (Q : Fin 4 → Set V) : Prop where
  sep : Pairwise fun i j ↦ Disjoint (Q i) (Q j)
  tied : ∀ i, Tied a b H (Q i)
  link : ∀ i, touch a b H (Q i) (Q (finRotate 4 i))

structure Circuit (a b : E → V) (H : Set E) (Q : Fin 4 → Set V)
    (z : Fin (n+1) → V) (e : Fin (n+1) → E) : Prop where
  loop : Loop a b H z e
  sub : Set.range z ⊆ ⋃ i, Q i
  path : ∀ i, Tied a b (Set.range e) (Q i ∩ Set.range z)
  order : ∃ j : Fin 4 → Fin (n+1), StrictMono j ∧ ∀ i, z (j i) ∈ Q i

def Label : Prop :=
  ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E}
    (z : Fin (n+1) → V), 2 ≤ n → Injective z → (∀ i, Adj a b H (z i) (z (finRotate _ i))) →
    ∃ e, Loop a b H z e

structure Row (a b : E → V) (H : Set E) (s t : V) (l : Fin n → V) : Prop where
  pos : 0 < n
  inj : Injective l
  steps : ∀ i j, i.val+1 = j.val → Adj a b H (l i) (l j)
  start : ∀ i, i.val = 0 → l i = s
  last : ∀ i, i.val+1 = n → l i = t

def Glue : Prop :=
  ∀ {E V : Type} {n m : ℕ} {a b : E → V} {H : Set E}
    {s t w v : V} {l : Fin n → V} {r : Fin m → V},
    Row a b H s t l → Row a b H w v r → Disjoint (Set.range l) (Set.range r) →
    Adj a b H t w → Row a b H s v (Fin.append l r)

def Draw : Prop :=
  ∀ {E V : Type} {a b : E → V} {H : Set E} {Q : Fin 4 → Set V},
    Frame a b H Q → ∃ (n : ℕ) (z : Fin (n+1) → V) (e : Fin (n+1) → E), Circuit a b H Q z e

end GroupOptimization.GeneralDeltaIP.Sectors

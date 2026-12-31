import GeneralDeltaChallenges.RoomsRaw

/-! # Four disjoint exits from a block to the corners -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rooms

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery

variable {E V I J : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B Z : Set V} {P : ℕ → ℕ → Set V} {W : Drawing a b H h}

def block (P : ℕ → ℕ → Set V) (x y : ℕ) := rect P x y (x+1) (y+1)

def exits (a b : E → V) (H : Set E) (A B : Set V) (p : Fin 4 → V) :=
  ∃ D : Fin 4 → Set V, Pairwise (fun i j ↦ Disjoint (D i) (D j)) ∧
    ∀ i, D i ⊆ A ∧ Tied a b H (D i) ∧ (D i ∩ B).Nonempty ∧ p i ∈ D i

def Four : Prop :=
  ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V},
    Layout a b H P n → ∀ p : Fin 4 → V, (∀ i, p i ∈ P (cX n i) (cY n i)) →
    ∀ x y, x < n → y < n → exits a b H (area P n) (block P x y) p

def Entry : Prop :=
  ∀ {E V : Type} [Fintype V] {a b : E → V} {H : Set E} {A Z T B : Set V}
    {p : Fin 4 → V}, Torso.Small a b H A Z → T ⊆ A → B ⊆ A → Tied a b H B →
    Set.range p ⊆ Z → exits a b H T B p → (B ∩ Z).Nonempty

def Both : Prop :=
  ∀ {E V : Type} {a b : E → V} {H : Set E} {A B : Set V},
    A.Nonempty → B.Nonempty → Disjoint A B → Tied a b H (A ∪ B) → touch a b H A B

end GroupOptimization.GeneralDeltaIP.Rooms

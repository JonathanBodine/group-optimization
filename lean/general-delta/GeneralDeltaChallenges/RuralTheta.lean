import GeneralDeltaChallenges.RuralExit

/-! # A three-branch obstruction with three prescribed exits -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Torso

variable {E V F I J K M : Type} {d m n l k h i j : ℕ}
  {a b : E → V} {H L : Set E} {A U B C D S T X Y Z W : Set V} {x y s t : V}

def Choices (a b : E → V) (H : Set E) (X : Set V) (q : Fin 3 → V) :=
  ∀ x ∈ X \ Set.range q, ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    ∃ S ⊆ X, ∃ T ⊆ X, Tied a b H S ∧ Tied a b H T ∧ Disjoint S T ∧
      x ∈ S ∧ q i ∈ S ∧ q j ∈ T ∧ q k ∈ T

def Obstruction : Prop :=
  ∀ {E V : Type} [Fintype V] {n : ℕ} (a b : E → V) (H : Set E) (A X : Set V)
    (p : Fin n → V) (q : Fin 3 → V),
    Four a b H A (Set.range p) → Uncrossed a b H A p →
    X ⊆ A → 4 ≤ X.ncard → Exits a b H A (Set.range p) X q → ¬ Choices a b H X q

def body (q : Fin 3 → V) (R : Fin 3 → Bool → Set V) :=
  Set.range q ∪ {x | ∃ i j, x ∈ R i j}

structure Theta (a b : E → V) (H : Set E) (q : Fin 3 → V)
    (R : Fin 3 → Bool → Set V) : Prop where
  inj : Injective q
  avoid : ∀ i j k, q k ∉ R i j
  dis : ∀ i k, Disjoint (R i false) (R k true)
  meet : ∀ i k j, (R i j ∩ R k j).Nonempty
  connected : ∀ i j, Tied a b H (R i j) ∧ Tied a b H (insert (q i) (R i j))

def Three : Prop :=
  ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (q : Fin 3 → V)
    (R : Fin 3 → Bool → Set V), Theta a b H q R →
      4 ≤ (body q R).ncard ∧ Choices a b H (body q R) q

end GroupOptimization.GeneralDeltaIP.Rural

import GeneralDeltaChallenges.RuralFork

/-! # Three ordered contacts on one exposed path -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Torso

variable {E V F I J K M : Type} {d m n l k h i j : ℕ}
  {a b : E → V} {H L : Set E} {A U B C D S T X Y Z W : Set V} {x y s t : V}

structure Rails (a b : E → V) (H : Set E) (A D : Set V) (s t x y z : V)
    (P M Q : Set V) : Prop where
  one : P ⊆ A \ D
  two : M ⊆ A \ D
  three : Q ⊆ A \ D
  pm : Disjoint P M
  mq : Disjoint M Q
  pq : Disjoint P Q
  start : s ∈ P
  last : t ∈ Q
  first : x ∈ P
  middle : y ∈ M
  third : z ∈ Q
  left : Tied a b H P
  center : Tied a b H M
  right : Tied a b H Q
  before : Tied a b H (insert x M)
  after : Tied a b H (insert z M)

def Sections : Prop :=
  ∀ {E V : Type} {n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
    (p : Fin (n+1) → V), Walk a b H p → Set.range p ⊆ A →
    ∀ i j k, i < j → j < k →
    ∃ P M Q, Rails a b H A (A \ Set.range p) (p 0) (p (Fin.last n))
      (p i) (p j) (p k) P M Q

def ring (s t : V) (w : Fin n → V) : Fin (n+2) → V := Fin.cons s (Fin.cons t w)

def Both : Prop :=
  ∀ {E V : Type} {n : ℕ} (a b : E → V) (H : Set E) (A D : Set V)
    (s t x y z : V) (w : Fin n → V) (P M Q S T : Set V),
    D ⊆ A → Rails a b H A D s t x y z P M Q →
    Fork a b H D (Set.range w) x y z S T → (S ∩ Set.range w).Nonempty →
    ¬ Uncrossed a b H A (ring s t w)

def Bridge : Prop :=
  ∀ {E V : Type} {n : ℕ} (a b : E → V) (H : Set E) (A D : Set V)
    (s t x y z : V) (w : Fin n → V) (P M Q S T : Set V),
    D ⊆ A → Rails a b H A D s t x y z P M Q →
    Fork a b H D (Set.range w) x y z S T → Feeds a b H D (Set.range w) →
    Uncrossed a b H A (ring s t w) →
    ∃ (q : Fin 3 → V) (R : Fin 3 → Bool → Set V), Theta a b H q R ∧
      body q R ⊆ A ∧ Exits a b H A (Set.range (ring s t w)) (body q R) q

def NoFork : Prop :=
  ∀ {E V : Type} [Fintype V] {m n : ℕ} (a b : E → V) (H : Set E)
    (A : Set V) (p : Fin (m+1) → V) (w : Fin n → V),
    Walk a b H p → Set.range p ⊆ A →
    let r := ring (p 0) (p (Fin.last m)) w
    Four a b H A (Set.range r) → Uncrossed a b H A r →
    Feeds a b H (A \ Set.range p) (Set.range w) →
    ∀ i j k, i < j → j < k → ∀ S T, ¬ Fork a b H (A \ Set.range p) (Set.range w)
      (p i) (p j) (p k) S T

end GroupOptimization.GeneralDeltaIP.Rural

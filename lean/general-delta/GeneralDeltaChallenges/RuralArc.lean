import GeneralDeltaChallenges.Rural

/-! # Joining consecutive vertices of a rim -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Torso

variable {E V F I J K M : Type} {d m n l k h i j : ℕ}
  {a b : E → V} {H L : Set E} {A U B C D S T X Y Z W : Set V} {x y s t : V}

def Arc (a b : E → V) (H : Set E) (A Z : Set V) (x y : V) (T : Set V) :=
  T ⊆ A \ Z ∧ Tied a b H T ∧
    ((T = ∅ ∧ Adj a b H x y) ∨
      ((∃ u ∈ T, Adj a b H u x) ∧ ∃ v ∈ T, Adj a b H v y))

def Extend : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (A Z : Set V)
    (x y : V) (T : Set V), Arc a b H A Z x y T →
    Arc a b H A Z y x T ∧ Tied a b H (insert x (insert y T))

def Boundary : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (A Z : Set V) (x y : V),
    Adj Prod.fst Prod.snd (roads a b H A Z) x y ↔
    x ∈ Z ∧ y ∈ Z ∧ x ≠ y ∧ ∃ T, Arc a b H A Z x y T

def Usable : Prop :=
  ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (A Z : Set V),
    Z ⊆ A → Four a b H A Z → ∀ x ∈ Z, (∃ v ∈ A, v ≠ x ∧ Adj a b H x v) →
    ∃ y ∈ Z, y ≠ x ∧ ∃ T, Arc a b H A Z x y T

def Consecutive : Prop :=
  ∀ {E V : Type} [Fintype V] {n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
    (p : Fin (n+1) → V), Injective p → Set.range p ⊆ A →
    Four a b H A (Set.range p) → Uncrossed a b H A p →
    (∀ x ∈ Set.range p, ∃ v ∈ A, v ≠ x ∧ Adj a b H x v) →
    ∃ i : Fin n, ∃ T, Arc a b H A (Set.range p) (p i.castSucc) (p i.succ) T

end GroupOptimization.GeneralDeltaIP.Rural

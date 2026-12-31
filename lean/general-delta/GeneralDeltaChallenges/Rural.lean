import GeneralDeltaChallenges.TorsoCore

/-! # A path exposing one face between consecutive rim vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Torso

variable {E V F I J K M : Type} {d m n l k h i j : ℕ}
  {a b : E → V} {H L : Set E} {A U B C D S T X Y Z W : Set V} {x y s t : V}

def Joins (a b : E → V) (H : Set E) (A : Set V) (s t : V) :=
  ∃ P ⊆ A, Tied a b H P ∧ s ∈ P ∧ t ∈ P

def Feeds (a b : E → V) (H : Set E) (D W : Set V) :=
  ∀ x ∈ D, ∃ S ⊆ D, Tied a b H S ∧ x ∈ S ∧ (S ∩ W).Nonempty

structure Available (a b : E → V) (H : Set E) (A W : Set V) (s t : V)
    (D : Set V) : Prop where
  inside : D ⊆ A
  contains : W ⊆ D
  feeds : Feeds a b H D W
  joins : Joins a b H (A \ D) s t

def Reserve : Prop :=
  ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E)
    (A W : Set V) (s t : V), W ⊆ A → Joins a b H (A \ W) s t →
    ∃ D, Available a b H A W s t D ∧
      ∀ x ∈ A \ D, (∃ y ∈ D, Adj a b H x y) →
        ¬ Joins a b H ((A \ D) \ {x}) s t

def necessary (a b : E → V) (H : Set E) (A : Set V) (s t : V) :=
  {x ∈ A | ¬ Joins a b H (A \ {x}) s t}

def Two : Prop :=
  ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (A : Set V) (s t : V),
    Joins a b H A s t →
    ∀ T ⊆ A \ necessary a b H A s t, Tied a b H T →
      (fringe a b H (necessary a b H A s t) T).ncard ≤ 2

def Exhaust : Prop :=
  ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E)
    (A W : Set V) (s t : V) (D : Set V), Four a b H A (insert s (insert t W)) →
    Available a b H A W s t D →
    (∀ x ∈ A \ D, (∃ y ∈ D, Adj a b H x y) →
      ¬ Joins a b H ((A \ D) \ {x}) s t) →
    A \ D ⊆ necessary a b H (A \ D) s t

def Induced (a b : E → V) (H : Set E) (p : Fin (n+1) → V) :=
  Walk a b H p ∧
    ∀ i j, i < j → Adj a b H (p i) (p j) → i.val+1 = j.val

def Straight : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (A : Set V) (s t : V),
    s ≠ t → Joins a b H A s t → A ⊆ necessary a b H A s t →
    ∃ (n : ℕ) (p : Fin (n+2) → V), Induced a b H p ∧
      p 0 = s ∧ p (Fin.last (n+1)) = t ∧ Set.range p = A

def Expose : Prop :=
  ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E)
    (A W : Set V) (s t : V), Four a b H A (insert s (insert t W)) →
    W ⊆ A → s ≠ t → Joins a b H (A \ W) s t →
    ∃ (n : ℕ) (p : Fin (n+2) → V), Induced a b H p ∧
      p 0 = s ∧ p (Fin.last (n+1)) = t ∧ Set.range p ⊆ A \ W ∧
      Feeds a b H (A \ Set.range p) W

end GroupOptimization.GeneralDeltaIP.Rural

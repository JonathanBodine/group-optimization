import GeneralDeltaChallenges.TiersLayers

/-! # Rectangular blocks of connected sets on the wall -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rooms

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery

variable {E V I J : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B Z : Set V} {P : ℕ → ℕ → Set V} {W : Drawing a b H h}

def touch (a b : E → V) (H : Set E) (A B : Set V) :=
  ∃ s ∈ A, ∃ t ∈ B, Adj a b H s t

structure Layout (a b : E → V) (H : Set E) (P : ℕ → ℕ → Set V) (n : ℕ) : Prop where
  live : ∀ i j, i ≤ n → j ≤ n → (P i j).Nonempty
  tied : ∀ i j, i ≤ n → j ≤ n → Tied a b H (P i j)
  apart : ∀ i j s t, i ≤ n → j ≤ n → s ≤ n → t ≤ n →
    ∀ w ∈ P i j, w ∈ P s t → i = s ∧ j = t
  across : ∀ i j, i < n → j ≤ n → touch a b H (P i j) (P (i+1) j)
  along : ∀ i j, i ≤ n → j < n → touch a b H (P i j) (P i (j+1))

def rect (P : ℕ → ℕ → Set V) (x y u v : ℕ) :=
  {w | ∃ i j, x ≤ i ∧ i ≤ u ∧ y ≤ j ∧ j ≤ v ∧ w ∈ P i j}

def area (P : ℕ → ℕ → Set V) (n : ℕ) := rect P 0 0 n n

def Rect : Prop :=
  ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V},
    Layout a b H P n → ∀ x y u v, x ≤ u → u ≤ n → y ≤ v → v ≤ n →
    (rect P x y u v).Nonempty ∧ Tied a b H (rect P x y u v)

def Square : Prop :=
  ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V},
    Layout a b H P n → ∀ x y k, x+k ≤ n → y+k ≤ n →
      Tiers.Square a b H (rect P x y (x+k) (y+k)) k

end GroupOptimization.GeneralDeltaIP.Rooms

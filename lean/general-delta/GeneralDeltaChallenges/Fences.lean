import GeneralDeltaChallenges.RectangleClean

/-! # Levels from an ordered family of connected separators -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fences

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery Rooms Terrace

variable {E V I J : Type} {h n m k r l i j : ℕ} {a b : E → V} {H : Set E}
  {A B C D X Y Z U S T : Set V} {R : ℕ → Set V} {o : V} {G : Scene E V}
  {f : V → ℕ} {P : ℕ → ℕ → Set V}

def seeds (X : Set V) (R : ℕ → Set V) (i : ℕ) :=
  X ∪ {v | ∃ j, 0 < j ∧ j < i ∧ v ∈ R j}

def later (Y : Set V) (R : ℕ → Set V) (l i : ℕ) :=
  Y ∪ {v | ∃ j, i < j ∧ j ≤ l ∧ v ∈ R j}

structure Chain (a b : E → V) (H : Set E) (U X Y : Set V) (R : ℕ → Set V) (l : ℕ) : Prop where
  low : X ⊆ U
  high : Y ⊆ U
  body : ∀ i, 0 < i → i ≤ l → R i ⊆ U ∧ (R i).Nonempty ∧ Tied a b H (R i)
  left : ∀ i, 0 < i → i ≤ l → Disjoint (seeds X R i) (R i)
  right : ∀ i, 0 < i → i ≤ l → Disjoint (later Y R l i) (R i)
  stop : ∀ i, 0 < i → i ≤ l → ∀ S ⊆ U, Tied a b H S → Disjoint S (R i) →
    (S ∩ seeds X R i).Nonempty → Disjoint S (later Y R l i)

def bank (a b : E → V) (H : Set E) (U X : Set V) (R : ℕ → Set V) (i : ℕ) :=
  sector a b H (U \ R i) (seeds X R i)

def Banks : Prop :=
  ∀ {E V : Type} {a b : E → V} {H : Set E} {U X Y : Set V} {R : ℕ → Set V} {l : ℕ},
    Chain a b H U X Y R l → ∀ i, 0 < i → i ≤ l →
    let D := bank a b H U X R i
    seeds X R i ⊆ D ∧ D ⊆ U \ R i ∧ Disjoint D (later Y R l i) ∧
    (∀ x ∈ D, ∀ y ∈ U, Adj a b H x y → y ∈ D ∪ R i) ∧
    (i < l → D ∪ R i ⊆ bank a b H U X R (i+1))

def Difference : Prop :=
  ∀ {E V : Type} {a b : E → V} {H : Set E} {U X Y : Set V} {R : ℕ → Set V} {l : ℕ},
    Chain a b H U X Y R l → ∀ i, 0 < i → i < l →
    let B := bank a b H U X R (i+1) \ bank a b H U X R i
    B.Nonempty ∧ Tied a b H B

def Number : Prop :=
  ∀ {V : Type} (D : ℕ → Set V) (l : ℕ),
    (∀ i, 0 < i → i < l → D i ⊆ D (i+1)) →
    ∃ f : V → ℕ, (∀ v, f v ≤ l) ∧ ∀ i, 0 < i → i ≤ l → ∀ v, f v < i ↔ v ∈ D i

structure Levels (a b : E → V) (H : Set E) (U X Y : Set V) (f : V → ℕ) (l : ℕ) : Prop where
  route : Route a b H U f
  rows : Rows a b H U f l
  start : ∀ v ∈ X, f v = 0
  endAt : ∀ v ∈ Y, f v = l
  off : ∀ v ∉ U, f v = l
  buffer : ∀ v ∈ Y, ∀ w, Adj a b H v w → f w = l

def Assign : Prop :=
  ∀ {E V : Type} {a b : E → V} {H : Set E} {U X Y : Set V} {R : ℕ → Set V} {l : ℕ},
    Chain a b H U X Y R l → 0 < l → vertices a b H ⊆ U →
    ∃ f, Levels a b H U X Y f l

end GroupOptimization.GeneralDeltaIP.Fences

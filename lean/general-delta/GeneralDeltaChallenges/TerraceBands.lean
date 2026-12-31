import GeneralDeltaChallenges.TerraceInduced

/-! # Intermediate levels of an ordinary graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrace

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal Grid Scenery Linkage Strip Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

def slice (U : Set V) (f : V → ℕ) (k : ℕ) := {x | x ∈ U ∧ f x = k}

def band (U : Set V) (f : V → ℕ) (i j : ℕ) := {x | x ∈ U ∧ i ≤ f x ∧ f x ≤ j}

def Step (f : V → ℕ) (x y : V) := f x ≤ f y + 1 ∧ f y ≤ f x + 1

structure Route (a b : E → V) (H : Set E) (U : Set V) (f : V → ℕ) : Prop where
  live : ∀ e ∈ H, a e ∈ U ∧ b e ∈ U
  step : ∀ e ∈ H, Step f (a e) (b e)

def Rows (a b : E → V) (H : Set E) (U : Set V) (f : V → ℕ) (l : ℕ) :=
  ∀ i : ℕ, 0 < i → i < l →
    (slice U f i).Nonempty ∧ Tied a b H (slice U f i)

def Intermediate : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (U : Set V) (f : V → ℕ),
    Route a b H U f → ∀ A, Tied a b H A →
    ∀ x ∈ A, x ∈ U → ∀ y ∈ A, ∀ k, f x ≤ k → k ≤ f y → meets (slice U f k) A

def Bands : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (U : Set V) (f : V → ℕ)
    (l i j : ℕ), Route a b H U f → Rows a b H U f l →
    0 < i → i ≤ j → j < l →
    let B := induced a b H (band U f i j)
    ∃ L, layers (sub a B) (sub b B) (slice U f i) (slice U f j) L ∧ L.ncard = j+1-i

def LiftCut : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (U : Set V) (f : V → ℕ)
    (Y : Set V) (i j w : ℕ), Route a b H U f → 0 < i → i ≤ j →
    (∀ y ∈ Y, j < f y) →
    let B := induced a b H (band U f i j)
    separated (sub a B) (sub b B) (slice U f i) (slice U f j) w →
    ∃ D K, Barrier (sub a H) (sub b H) (slice U f 0) Y D K ∧ K.ncard ≤ w + 1

end GroupOptimization.GeneralDeltaIP.Terrace

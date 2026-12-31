import GeneralDeltaChallenges.SurfaceDisk

/-! # Nested separators in a graph with integer heights -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rings

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Linkage Scenery Strip
open Terrace (sub induced)

variable {E V F I J K M X Y Z : Type} {d h m n t k l i j w r s : ℕ}

def ring (f : V → ℕ) (i : ℕ) := {x | f x = 2*i}

def outerEdges (a b : E → V) (H : Set E) (f : V → ℕ) (i : ℕ) :=
  {e | e ∈ H ∧ (f (a e) < 2*i ∨ f (b e) < 2*i)}

def belt (a b : E → V) (H : Set E) (f : V → ℕ) (i : ℕ) :=
  induced a b H (ring f i)

def step (f : V → ℕ) (x y : V) :=
  ∀ i : ℕ, (f x < 2*i → f y ≤ 2*i) ∧ (f y < 2*i → f x ≤ 2*i)

def Graded (a b : E → V) (H : Set E) (f : V → ℕ) :=
  ∀ e ∈ H, step f (a e) (b e)

def Intermediate : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (f : V → ℕ),
    Graded a b H f → ∀ A, Tied a b H A →
    ∀ x ∈ A, ∀ y ∈ A, ∀ i, f x ≤ 2*i → 2*i ≤ f y → meets (ring f i) A

def Prefix : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (f : V → ℕ),
    Graded a b H f → ∀ i T, Tied a b H T →
    ∀ x ∈ T, f x < 2*i → meets (ring f i) T →
    ∃ B ⊆ T, Tied a b (outerEdges a b H f i) B ∧ x ∈ B ∧ meets (ring f i) B

def InRing : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (f : V → ℕ)
    (U : Set V) (i : ℕ), Tied a b H (ring f i ∩ U) →
    Tied a b (belt a b H f i) (ring f i ∩ U)

end GroupOptimization.GeneralDeltaIP.Rings

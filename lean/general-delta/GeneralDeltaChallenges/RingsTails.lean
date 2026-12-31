import GeneralDeltaChallenges.RingsApproach

/-! # Passing the disjoint tails to the inner annulus -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rings

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Linkage Scenery Strip
open Terrace (sub induced)

variable {E V F I J K M X Y Z : Type} {d h m n t k l i j w r s : ℕ}

def rest (a b : E → V) (H : Set E) (D : Set V) :=
  induced a b H Dᶜ

def annulus (a b : E → V) (H : Set E) (f : V → ℕ) (D : Set V) (j : ℕ) :=
  rest a b (outerEdges a b H f j) D

def Tails : Prop :=
  ∀ {E V I : Type} (a b : E → V) (H : Set E) (f : V → ℕ)
    (D K : Set V) (p : I → V) (j : ℕ),
    Graded a b H f → (∀ x ∈ K, f x < 2*j) → Disjoint D K →
    Injective p → Set.range p = K →
    (∃ g, Connects (sub a H) (sub b H) (D ∪ K)ᶜ K (ring f j) g) →
    let L := annulus a b H f D j
    Journey.Paths (sub a L) (sub b L) p (ring f j)

def list (f : V → ℕ) (i : ℕ) (k : Fin t) := ring f (i+k.val+1)

def Nest : Prop :=
  ∀ {E V I : Type} (a b : E → V) (H : Set E) (f : V → ℕ)
    (p : I → V) (Y : Set V) (i j t : ℕ), Graded a b H f → i+t < j →
    (∀ x, f (p x) ≤ 2*i) → (∀ x ∈ Y, 2*j ≤ f x) →
    (∀ k, i < k → k < j → Tied a b H (ring f k)) →
    Journey.Nest (sub a H) (sub b H) p Y (list (t := t) f i)

def Inner : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (f : V → ℕ)
    (D : Set V) (i j k : ℕ), (∀ x ∈ D, f x < 2*i) → i ≤ k → k < j →
    belt a b H f k ⊆ annulus a b H f D j ∧
    (Tied a b H (ring f k) → Tied a b (annulus a b H f D j) (ring f k))

end GroupOptimization.GeneralDeltaIP.Rings

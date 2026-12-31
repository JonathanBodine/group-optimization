import GeneralDeltaChallenges.RingsTwin

/-! # A barrier taking its order from the outer cycle -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rings

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Linkage Scenery Strip
open Terrace (sub induced)

variable {E V F I J K M X Y Z : Type} {d h m n t k l i j w r s : ℕ}

def Lower : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (f : V → ℕ)
    (X D K : Set V) (i : ℕ), Graded a b H f → (∀ x ∈ X, f x < 2*i) →
    Barrier (sub a H) (sub b H) X (ring f i) D K →
    let A := D ∩ {x | f x < 2*i}
    let B := K ∩ {x | f x ≤ 2*i}
    ∀ j, i ≤ j → Barrier (sub a H) (sub b H) X (ring f j) A B

def Approach : Prop :=
  ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (f : V → ℕ)
    (X D K : Set V) (P : Set (Set V)) (i j : ℕ), Graded a b H f →
    (∀ x ∈ X, f x < 2*i) → i < j →
    Barrier (sub a H) (sub b H) X (ring f i) D K →
    paths (sub a H) (sub b H) X (ring f j) P → K.ncard = P.ncard →
    ∃ A, Barrier (sub a H) (sub b H) X (ring f j) A K ∧
      (∀ x ∈ A, f x < 2*i) ∧ (∀ x ∈ K, f x ≤ 2*i) ∧
      (∃ g, Connects (sub a H) (sub b H) A K X g) ∧
      (∃ g, Connects (sub a H) (sub b H) (A ∪ K)ᶜ K (ring f j) g)

end GroupOptimization.GeneralDeltaIP.Rings

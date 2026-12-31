import GeneralDeltaChallenges.TerraceBands

/-! # A tight barrier that misses the deep part of the graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrace

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal Grid Scenery Linkage Strip Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

def Traffic (a b : E → V) (H : Set E) (U : Set V) (f : V → ℕ)
    (Y : Set V) (n : ℕ) :=
  ∃ P, paths (sub a H) (sub b H) (slice U f (2*n)) Y P ∧ n ≤ P.ncard

def WallOff : Prop :=
  ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (U : Set V) (f : V → ℕ)
    (Y D K : Set V) (n : ℕ), Route a b H U f → Rows a b H U f (3*n) →
    (∀ y ∈ Y, 3*n ≤ f y) → Traffic a b H U f Y n →
    Barrier (sub a H) (sub b H) (slice U f 0) Y D K → K.ncard + 1 < n →
    ∃ l, 2*n < l ∧ l < 3*n ∧ Disjoint (slice U f l) (D ∪ K)

def Early : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (U : Set V) (f : V → ℕ)
    (Y D K : Set V) (l : ℕ), Route a b H U f →
    Barrier (sub a H) (sub b H) (slice U f 0) Y D K →
    0 < l → Disjoint (slice U f l) (D ∪ K) →
    let Z := {x | x ∈ U ∧ f x < l}
    Barrier (sub a H) (sub b H) (slice U f 0) Y (D ∩ Z) (K ∩ Z)

def Exact : Prop :=
  ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (U : Set V) (f : V → ℕ)
    (Y : Set V) (n w : ℕ), Route a b H U f → Rows a b H U f (3*n) →
    (∀ y ∈ Y, 3*n ≤ f y) → Traffic a b H U f Y n → w+2 < n →
    (∃ D K, Barrier (sub a H) (sub b H) (slice U f 0) Y D K ∧ K.ncard ≤ w+1) →
    ∃ D K, Barrier (sub a H) (sub b H) (slice U f 0) Y D K ∧
      D ∪ K ⊆ {x | x ∈ U ∧ f x < 3*n} ∧ K.ncard ≤ w+1 ∧
      ∃ g, Connects (sub a H) (sub b H) (D ∪ K)ᶜ K Y g

end GroupOptimization.GeneralDeltaIP.Terrace

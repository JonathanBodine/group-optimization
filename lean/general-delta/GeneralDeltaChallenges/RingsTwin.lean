import GeneralDeltaChallenges.Rings

/-! # Two distant rings with equal disjoint path counts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rings

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Linkage Scenery Strip
open Terrace (sub induced)

variable {E V F I J K M X Y Z : Type} {d h m n t k l i j w r s : ℕ}

def bounded (a b : E → V) (H : Set E) (X Y : Set V) (w : ℕ) :=
  ∃ D K, Barrier (sub a H) (sub b H) X Y D K ∧ K.ncard ≤ w+1

def span (w t : ℕ) := (w+2)*(t+1)

def Repeat : Prop :=
  ∀ (g : ℕ → ℕ) (n w t : ℕ), (∀ i, n ≤ i → i ≤ n + span w t → g i ≤ w+1) →
    ∃ i j, n ≤ i ∧ i+t < j ∧ j ≤ n + span w t ∧ g i = g j

def Twin : Prop :=
  ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E)
    (X : Set V) (Y : ℕ → Set V) (n w t : ℕ),
    (∀ i, n ≤ i → i ≤ n + span w t → bounded a b H X (Y i) w) →
    ∃ i j D K P, n ≤ i ∧ i+t < j ∧ j ≤ n + span w t ∧
      Barrier (sub a H) (sub b H) X (Y i) D K ∧
      paths (sub a H) (sub b H) X (Y j) P ∧ K.ncard = P.ncard ∧ K.ncard ≤ w+1

end GroupOptimization.GeneralDeltaIP.Rings

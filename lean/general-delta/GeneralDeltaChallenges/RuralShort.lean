import GeneralDeltaChallenges.RuralArc

/-! # Removing superfluous visits to the boundary -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Torso

variable {E V F I J K M : Type} {d m n l k h i j : ℕ}
  {a b : E → V} {H L : Set E} {A U B C D S T X Y Z W : Set V} {x y s t : V}

def alternating (i j k l : Fin n) :=
  (i < j ∧ j < k ∧ k < l) ∨ (j < i ∧ i < l ∧ l < k)

def Shorten : Prop :=
  ∀ {E V : Type} {n : ℕ} (a b : E → V) (H : Set E) (A : Set V) (p : Fin n → V),
    Injective p → ∀ S ⊆ A, Tied a b H S →
    ∀ i j k l, alternating i j k l → p i ∈ S → p k ∈ S → p j ∉ S → p l ∉ S →
    ∃ u v T, alternating u j v l ∧ p u ∈ S ∧ p v ∈ S ∧ T ⊆ S ∧
      Arc a b H A (Set.range p) (p u) (p v) T

def Normalize : Prop :=
  ∀ {E V : Type} {n : ℕ} (a b : E → V) (H : Set E) (A : Set V) (p : Fin n → V),
    Injective p → ¬ Uncrossed a b H A p →
    ∃ i j k l S T, i < j ∧ j < k ∧ k < l ∧ Disjoint S T ∧
      Arc a b H A (Set.range p) (p i) (p k) S ∧
      Arc a b H A (Set.range p) (p j) (p l) T

end GroupOptimization.GeneralDeltaIP.Rural

import GeneralDeltaChallenges.AngularAtlas

/-! # Connecting two paths across a selected ring -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Angular

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Journey PairRepair Transport

variable {E V F I J K M X Y Z : Type} {d h m n t k l r b : ℕ}

def internal (a b : E → V) (A : Set V) := {e | a e ∈ A ∧ b e ∈ A}

structure Bridge (a b : E → V) (Z : Set E) (A B C : Set V) : Prop where
  tied : Tied a b Z C
  start : meets A C
  stop : Disjoint C B
  last : ∃ x ∈ C, ∃ y ∈ B, Adj a b Z x y ∧ Tied a b Z (insert y (C \ A))

def BridgeCut : Prop :=
  ∀ {E V : Type} (a b : E → V) (Z : Set E) (A B S : Set V), Disjoint A B →
    Tied a b (Z ∪ internal a b A ∪ internal a b B) S → meets A S → meets B S →
    ∃ C, Bridge a b Z A B C

def BridgeEdge : Prop :=
  ∀ {E V : Type} {a b : E → V} {Z : Set E} {A B C : Set V},
    Bridge a b Z A B C → C ⊆ vertices a b Z

end GroupOptimization.GeneralDeltaIP.Angular

import GeneralDeltaChallenges.JourneyPosts
import GeneralDeltaChallenges.TransportSphere

/-! # Binary paths with prescribed ends -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Angular

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Journey PairRepair Transport

variable {E V F I J K M X Y Z : Type} {d h m n t k l r b : ℕ}

def Sends [Fintype E] (a b : E → V) (z : Bits E) (x y : V) :=
  ∀ w : Bits V, Clique.cuts a b w ⬝ᵥ z = w x + w y

def Inside (a b : E → V) (z : Bits E) (A : Set V) :=
  ∀ e, z e ≠ 0 → a e ∈ A ∧ b e ∈ A

def Send : Prop :=
  ∀ {E V : Type} [Fintype E] (a b : E → V) (A : Set V),
    whole a b A → ∀ x ∈ A, ∀ y ∈ A, ∃ z, Sends a b z x y ∧ Inside a b z A

def Follow : Prop :=
  ∀ {E V : Type} [Fintype E] (a b : E → V) (z : Bits E) (x y : V),
    Sends a b z x y → ∃ A, Tied a b {e | z e ≠ 0} A ∧ x ∈ A ∧ y ∈ A

end GroupOptimization.GeneralDeltaIP.Angular

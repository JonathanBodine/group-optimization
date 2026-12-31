import GeneralDeltaChallenges.PortMatching
import GeneralDeltaChallenges.WallGraphPaths
import GeneralDeltaChallenges.TraversalMesh

/-! # Successor assignments for disjoint paths with two prescribed ends -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Journey

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open DirectedPaths WallGraph Traversal

variable {E V F I J K M X : Type} {d h m n t k l r b : ℕ}

def allowed (D : Digraph V) (S T : Finset V) (x y : V) :=
  (x ∈ T ∧ y ∈ S) ∨ (x ∉ T ∧ y ∉ S ∧ (x = y ∨ D.Adj x y))

def Permute : Prop :=
  ∀ {V : Type} [Fintype V] (D : Digraph V) (S T : Finset V) (n : ℕ)
    (L : Linkage D n), L.starts = S → L.ends = T →
    ∃ τ : V → V, Bijective τ ∧ (∀ x, allowed D S T x (τ x)) ∧
      (∀ x ∉ T, x = τ x ∨ L.arcGraph.Adj x (τ x)) ∧
      ∀ x, ¬ L.UsesVertex x → τ x = x

def Follow : Prop :=
  ∀ {V : Type} [Fintype V] (D : Digraph V) (S T : Finset V) (n : ℕ) (σ : V → V),
    S.card = n → T.card = n → Bijective σ → (∀ x, allowed D S T x (σ x)) →
    ∃ L : Linkage D n, L.starts = S ∧ L.ends = T ∧
      ∀ ⦃x y⦄, L.arcGraph.Adj x y → x ∉ T ∧ y ∉ S ∧ σ x = y

end GroupOptimization.GeneralDeltaIP.Journey

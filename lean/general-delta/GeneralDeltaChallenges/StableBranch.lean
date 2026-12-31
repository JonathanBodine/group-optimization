import GeneralDeltaChallenges.StableCore

/-! # Branching on a prescribed pattern in a touched vertex set -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {V : Type} (G : Graph V) (A B P : Finset V)

/-- Discard the touched vertices and all neighbors of the selected pattern. -/
def remainder := A.filter fun v ↦ v ∉ B ∧ ∀ u ∈ P, ¬ G.adj u v

structure BranchFacts : Prop where
  sub : remainder G A B P ⊆ A \ B
  extend : ∀ S ⊆ remainder G A B P, Independent G S →
    P ∪ S ⊆ A ∧ Independent G (P ∪ S) ∧ Disjoint P S
  restrict : ∀ Y ⊆ A, Independent G Y → Y ∩ B = P →
    Y \ P ⊆ remainder G A B P ∧ Independent G (Y \ P)
  pack : ∀ {r : ℕ}, Pack G A (r+1) → Odd G B → Pack G (remainder G A B P) r

def BranchReduction : Prop :=
  ∀ {V : Type} (G : Graph V) (A B P : Finset V),
    B ⊆ A → P ⊆ B → Independent G P → BranchFacts G A B P

end GroupOptimization.GeneralDeltaIP.Stable

import GeneralDeltaChallenges.GridBlocks

/-! # Binary bundles and their relation to independent circuits -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E]

/-- Binary dependencies on a set, extended by zero to the original labels. -/
def Dep (U : Space E) (S : Set E) : Prop :=
  ∃ x ∈ dual U, activeOn Set.univ x = S

/-- Every dependency is constant on each strand and any pair of different
strands together is a dependency. This allows all unions or just even unions. -/
structure Bundle (U : Space E) (P : Set (Set E)) : Prop extends Pieces P where
  whole : ∀ S ⊆ ⋃₀ P, Dep U S → ∀ C ∈ P, S ∩ C = ∅ ∨ C ⊆ S
  pair : ∀ C ∈ P, ∀ D ∈ P, C ≠ D → Dep U (C ∪ D)

def CircuitSupport : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (S : Set E),
    (Circuit U S → Dep U S) ∧
    (Dep U S → S.Nonempty → ∃ C ⊆ S, Circuit U C) ∧
    (∀ T, Disjoint S T → overlap U S T = 0 → Dep U (S ∪ T) → Dep U S ∧ Dep U T)

def BlockBundle : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (A : Set E) (P : Set (Set E)) (ε : ℕ),
    Blocks U A P → (∀ C ∈ P, overlap U A C = ε) → Bundle U P

def BundleExtraction : Prop :=
  ∀ n d : ℕ, 4 ≤ n → 1 ≤ d → ∃ r : ℕ, 1 ≤ r ∧
    ∀ {E : Type} [Fintype E] (U : Space E),
      OmitBoth n U → r ≤ nullity U Set.univ →
      ∃ P : Set (Set E), P.ncard = d ∧ Bundle U P

end GroupOptimization.GeneralDeltaIP.Grid

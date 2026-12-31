import GeneralDeltaChallenges.GridOrdered

/-! # Extracting pairwise disjoint blocks across at most one common dimension -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

structure Pieces (P : Set (Set E)) : Prop where
  nonempty : ∀ C ∈ P, C.Nonempty
  apart : ∀ C ∈ P, ∀ D ∈ P, C ≠ D → Disjoint C D

/-- Each block has trivial intersection with the span of all others. -/
def Skew (U : Space E) (P : Set (Set E)) : Prop :=
  ∀ C ∈ P, overlap U C (⋃₀ (P \ {C})) = 0

/-- The blocks are circuits in the quotient by A, with mutually independent spans. -/
structure Blocks (U : Space E) (A : Set E) (P : Set (Set E)) : Prop extends Pieces P where
  outside : Disjoint A (⋃₀ P)
  circuit : ∀ C ∈ P, Circuit (center U A) C
  skew : Skew (center U A) P
  price : overlap U A (⋃₀ P) ≤ 1

def ExtractBlocks : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (C : ℕ → Set E) (e : E) (m : ℕ),
    1 ≤ m → Ordered U C e (1 + (m-1)*m) →
    ∃ A : Set E, ∃ P : Set (Set E), P.ncard = m ∧ Blocks U A P

def LevelBlocks : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (A : Set E) (P : Set (Set E)) (d : ℕ),
    Blocks U A P → 2*d ≤ P.ncard + 1 →
    ∃ Q ⊆ P, Q.ncard = d ∧ Blocks U A Q ∧
      ∃ ε : ℕ, ε ≤ 1 ∧ ∀ C ∈ Q, overlap U A C = ε

end GroupOptimization.GeneralDeltaIP.Grid

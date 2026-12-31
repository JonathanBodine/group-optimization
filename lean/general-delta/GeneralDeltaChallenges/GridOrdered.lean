import GeneralDeltaChallenges.GridCircuit

/-! # Ordered circuits with a marked last label -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

def band (C : ℕ → Set E) (a b : ℕ) : Set E := {x | ∃ i, a ≤ i ∧ i < b ∧ x ∈ C i}

structure Ordered (U : Space E) (C : ℕ → Set E) (e : E) (d : ℕ) : Prop where
  circuit : ∀ i < d, Circuit U (C i)
  apart : ∀ i < d, ∀ j < d, i ≠ j → Disjoint (C i) (C j)
  avoid : ∀ i < d, e ∉ C i
  split : ∀ j ≤ d, overlap U (band C 0 j) (insert e (band C j d)) ≤ 1

def AppendMarked : Prop :=
  ∀ {E : Type} [Fintype E] (U V : Space E) (C : ℕ → Set E) (D B : Set E)
    (e f : E) (d : ℕ), Ordered V C f d → Circuit U D → e ∉ D →
    Disjoint (insert e D) B → Compresses U V (insert e D) B f →
    ∃ L, Ordered U L e (d+1)

def OrderedCircuits : Prop :=
  ∀ n d : ℕ, 4 ≤ n → ∃ r : ℕ,
    ∀ {E : Type} [Fintype E] (U : Space E) (e : E),
      OmitBoth n U → r ≤ nullity U Set.univ → ∃ C : ℕ → Set E, Ordered U C e d

end GroupOptimization.GeneralDeltaIP.Grid

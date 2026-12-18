module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.GroupTheory.Coset.Card

/-!
# Positive sets in a ring family

Interfaces for Paper I, Theorem 1.2 and Section 3. Values of the reward outside the
family are unconstrained. The empty member and normalization are explicit hypotheses.
Complex characters are used multiplicatively, as in GroupOptimization.GainGraphs.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive

open scoped Classical

variable {V G : Type*} [DecidableEq V] [AddCommGroup G]

/-- A finite ring of sets need not contain the empty set or the whole ground set. -/
structure UnionInterClosed (L : Finset (Finset V)) : Prop where
  union : ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → X ∪ Y ∈ L
  inter : ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → X ∩ Y ∈ L

/-- Supermodularity only on the specified domain. -/
def RewardSupermodular (L : Finset (Finset V)) (F : Finset V → ℝ) : Prop :=
  ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → F X + F Y ≤ F (X ∩ Y) + F (X ∪ Y)

/-- Nontrivial complex-valued characters of the ambient group. -/
abbrev Test (G : Type*) [AddCommGroup G] := {χ : AddChar G ℂ // χ ≠ 1}

theorem card_test (G : Type*) [AddCommGroup G] [Fintype G] :
    Fintype.card (Test G) = Fintype.card G - 1 := by
  unfold Test
  rw [Fintype.card_subtype_compl (· = 1), Fintype.card_subtype_eq, AddChar.card_eq]

/-- Two deletion regions per character. The region indexed by i is Q minus N i.
The penultimate layer condition expresses that at most one set misses each point of Q. -/
structure Regions (L : Finset (Finset V)) (F : Finset V → ℝ) (g : V → G) (δ : ℝ) where
  T : Finset V
  Q : Finset V
  N : Test G × Bool → Finset V
  hT : T ∈ L
  hQ : Q ∈ L
  hN : ∀ i, N i ∈ L
  sub : ∀ i, N i ⊆ T
  top : ∀ ⦃X⦄, X ∈ L → X ⊆ T → F X ≤ F T
  cost : ∀ i, F T - δ ≤ F (N i)
  penult : ∀ v, v ∈ Q ↔ v ∈ T ∧ ∀ i j, v ∉ N i → v ∉ N j → i = j
  detect : ∀ i : Test G × Bool, i.1.val (∑ v ∈ Q \ N i, g v) ≠ 1

/-- Paper I, Theorem 1.2, with a variable depth to allow sharper special cases.
The same transversal must meet all strictly positive members. -/
def RewardBound (V G : Type*) [DecidableEq V] [AddCommGroup G] (d : ℕ) : Prop :=
  ∀ (L : Finset (Finset V)) (F : Finset V → ℝ) (g : V → G),
    UnionInterClosed L → ∅ ∈ L → RewardSupermodular L F → F ∅ = 0 →
    (∀ X ∈ L, (∑ v ∈ X, g v) = 0 → F X ≤ 0) →
    ∃ P : Finset V, P.card ≤ d ∧ ∀ X ∈ L, 0 < F X → (X ∩ P).Nonempty

end GroupOptimization.Positive

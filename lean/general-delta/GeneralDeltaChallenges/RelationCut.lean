import GeneralDeltaChallenges.RelationTypes

/-! # A cut separating marks from pure positions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M I : Type}

def pinned (T : Rel E M) (D : Set E) : Rel E M :=
  center T (Sum.inl '' D)

def Isolates (T : Rel E M) (D R : Set E) :=
  ∀ x ∈ pinned T D, (∀ e ∈ R, x (.inl e) = 0) → x = 0

def Separates (T : Rel E M) (R : Set E) (b : ℕ) :=
  ∃ S : Set (E ⊕ M), Set.range Sum.inr ⊆ S ∧ Disjoint S (Sum.inl '' R) ∧ cutOrder T S ≤ b

def Exposure : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Rel E M) (R : Set E) (b : ℕ),
    Faithful T → (∀ D, Disjoint D R → Isolates T D R →
      finrank (ZMod 2) (attainable T D) ≤ b) → Separates T R b

variable [Fintype M] [Fintype I]

def MinimalPure (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) :=
  ∀ L' g', Grouped T L' s r g' C → active L' = Set.univ →
    (pureSet L g).ncard ≤ (pureSet L' g').ncard

def Stable (T L : Rel E M) (g : M → I) (D : Set E) :=
  ∀ d ∈ D, ∀ i F, Literal L g d i F → (¬ ∃ e, Literal L g e i (fiber g i \ F)) →
    ∀ x ∈ pinned T (D ∩ rest L), residual d F x = 0

def ExposeResidual : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T L : Rel E M),
    Section T L → active L = Set.univ → ∀ D ⊆ rest L,
    ∀ d F, Reads L d F → (∃ x ∈ pinned T D, residual d F x ≠ 0) →
    ∃ y ∈ pinned T D, OneMore T L y ∧ residual d F y = 1

def Stabilize : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I), EvenMarks T → Maximum T s r →
    Grouped T L s r g C → active L = Set.univ →
    MinimalPure T L s r g C → ∀ D, Disjoint D (pureSet L g) →
    ∃ L' g', Grouped T L' s r g' C ∧ active L' = Set.univ ∧
      pureSet L' g' = pureSet L g ∧ Stable T L' g' D

def PinnedRank : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I), EvenMarks T → Maximum T s r →
    Grouped T L s r g C → active L = Set.univ →
    ∀ D, Disjoint D (pureSet L g) → Stable T L g D → Isolates T D (pureSet L g) →
      finrank (ZMod 2) (attainable T D) ≤ 2*r

def PureCut : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I), EvenMarks T → Maximum T s r →
    Grouped T L s r g C → active L = Set.univ →
    Faithful T → MinimalPure T L s r g C → Separates T (pureSet L g) (2*r)

end GroupOptimization.GeneralDeltaIP.Relations

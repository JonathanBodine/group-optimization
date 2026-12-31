import GeneralDeltaChallenges.RelationTests
import GeneralDeltaChallenges.Sum

/-! # Opening a fully grouped section away from its pure positions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M I : Type} [Fintype M]

def pattern (P : E → Set M) : Bits M →ₗ[ZMod 2] Bits (E ⊕ M) :=
  LinearMap.pi (Sum.elim (fun d ↦ parity (P d)) (fun a ↦ LinearMap.proj a))

def opened (T : Rel E M) (P : E → Set M) := T ⊔ LinearMap.range (pattern P)

def Readings (L : Rel E M) (g : M → I) (P : E → Set M) :=
  ∀ d ∉ pureSet L g, Typed L g d (P d)

def OpeningRank : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (P : E → Set M) (S : Set (E ⊕ M)),
    Grouped T L s r g C → active L = Set.univ → Readings L g P →
    Disjoint S (Sum.inl '' pureSet L g) →
      finrank (ZMod 2) (project (opened T P) S) + s ≤ finrank (ZMod 2) (project T S) + r

def Opening : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I), EvenMarks T → Maximum T s r →
    Grouped T L s r g C → active L = Set.univ →
    ∃ P, Readings L g P ∧
      (∀ D, Disjoint D (pureSet L g) → Generated (attainable (opened T P) D)) ∧
      ∀ S, Disjoint S (Sum.inl '' pureSet L g) →
        finrank (ZMod 2) (project (opened T P) S) + s ≤ finrank (ZMod 2) (project T S) + r

def Attach : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T W : Rel E M) (R : Set E)
    (a b : ℕ), T ≤ W → Separates T R a →
    (∀ D, Disjoint D R → Generated (attainable W D)) →
    (∀ S, Disjoint S (Sum.inl '' R) →
      finrank (ZMod 2) (project W S) ≤ finrank (ZMod 2) (project T S) + b) →
    Repaired T (a+b)

end GroupOptimization.GeneralDeltaIP.Relations

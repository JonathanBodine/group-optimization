import GeneralDeltaChallenges.CliqueGains
import GeneralDeltaChallenges.RelationGroups

/-! # Local scalar gains on the contacts of one component -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C : Type} {U W A : Space E} {S P : Set E} {n k b l : ℕ}

def contacts (X : Space E) (f : Bits E →ₗ[ZMod 2] Bits M) := live (X.map f)

def Carries (X : Space E) (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] ZMod 2)
    (i j : M) (b : ZMod 2) : Prop :=
  ∃ x, Pair.Elementary X x ∧ f x = pair i j ∧ g x = b

def ContactPairs : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (A : Space E) (S : Set E), Component A S →
    ∀ f : Bits E →ₗ[ZMod 2] Bits M,
    let X := center A Sᶜ
    (∀ x ∈ X, ∑ i, f x i = 0) → (contacts X f).ncard ≤ 3 →
    finrank (ZMod 2) (X.map f) ≤ 2 ∧
    (∀ x ∈ X, f x ≠ 0 → ∃ i ∈ contacts X f, ∃ j ∈ contacts X f, i ≠ j ∧ f x = pair i j) ∧
    (∀ i ∈ contacts X f, ∀ j ∈ contacts X f, i ≠ j → ∃ x, Pair.Elementary X x ∧ f x = pair i j)

/-- Either the gain comes from a potential on the contacts, or every
pair of contacts allows both bits except possibly one unordered pair. -/
def ScalarDichotomy : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (A : Space E) (S : Set E), Component A S →
    ∀ (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] ZMod 2),
    let X := center A Sᶜ
    finrank (ZMod 2) (X.map f) ≤ 2 →
    (∃ σ : Bits M, ∀ x ∈ X, g x = f x ⬝ᵥ σ) ∨
    (∀ y ∈ X.map f, y ≠ 0 → ∀ b : ZMod 2,
      (¬ ∃ x, Pair.Elementary X x ∧ f x = y ∧ g x = b) →
      ∀ z ∈ X.map f, z ≠ 0 → ∀ c : ZMod 2,
      (¬ ∃ x, Pair.Elementary X x ∧ f x = z ∧ g x = c) →
        y = z ∧ b = c ∧ ∃ w ∈ X.map f, w ≠ 0 ∧ w ≠ y)

def ScalarGraph : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (A : Space E) (S : Set E), Component A S →
    ∀ (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] ZMod 2),
    let X := center A Sᶜ
    (∀ x ∈ X, ∑ i, f x i = 0) → (contacts X f).ncard ≤ 3 →
    ∃ (σ : Bits M) (F : Set M), F ⊆ contacts X f ∧
      (∀ i ∈ contacts X f, ∀ j ∈ contacts X f, i ≠ j → ∀ b, Carries X f g i j b ↔
        b = σ i + σ j ∨ i ∈ F ∨ j ∈ F) ∧
      ((contacts X f).Nonempty → F = ∅ → ∀ x ∈ X, g x = f x ⬝ᵥ σ)

end GroupOptimization.GeneralDeltaIP.Clique

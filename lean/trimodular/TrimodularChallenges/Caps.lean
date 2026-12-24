module

public import TrimodularChallenges.Projection

/-! # Cap size, the four-site rule and the pair trace graph · Claims 7.A and 7.D -/

@[expose] public section
noncomputable section
namespace GroupOptimization.TrimodularIP

open Matrix Circuits Finset Function
open scoped Classical

namespace SiteSystem
variable (A : SiteSystem)

structure Cap (S : Finset A.ι) : Prop where
  inside : S ⊆ A.I
  pair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → A.Hit {i,j}
  triple : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k → ¬ A.Hit {i,j,k}

def Ordinary (S : Finset A.ι) : Prop := A.Cap S ∧ ∀ T ⊆ S, ¬ A.Marked T

/-- Joint columns up to signs, tested by applying a common row basis. -/
def SignedJointColumns {τ : Type} (u : τ → Fin A.n → ℝ) : Prop :=
  ∃ (b : Fin A.n → A.ι) (j : τ ↪ Fin A.n),
    ((realMat A.D).submatrix b id).det ≠ 0 ∧
    ∀ t k, |(realMat A.D *ᵥ u t) (b k)| = if k = j t then 1 else 0

end SiteSystem

/-- Only the three links incident to the common site p are needed for
the four-site rule. In particular these hold under complete linkage. -/
def CapSizeAndFourSites : Prop :=
  ∀ A : SiteSystem, A.Local →
    (∀ S, A.Cap S → S.card ≤ 7) ∧
    (∀ p i j k, p ≠ i → p ≠ j → p ≠ k → i ≠ j → i ≠ k → j ≠ k →
      A.Hit {p,i} → A.Hit {p,j} → A.Hit {p,k} →
      ¬ A.Hit {p,i,j} → ¬ A.Hit {p,i,k} → ¬ A.Hit {p,j,k} → ¬ A.Hit {i,j,k})

def FullStar {α : Type} (G : α → α → Prop) : Prop :=
  ∃ i, ∀ a b, a ≠ b → (G a b ↔ a = i ∨ b = i)

def DoubleStar {α : Type} (G : α → α → Prop) : Prop :=
  ∃ i j, i ≠ j ∧ ∀ a b, a ≠ b → (G a b ↔ (a = i ∨ b = i) ∨ (a = j ∨ b = j))

/-- The extra column has index none. The chosen pair traces are specified
by their values on all columns. Nonnegative joint columns suffice, including
every family of joint unit lifts. -/
def GraphsOfPairTraces : Prop :=
  ∀ (A : SiteSystem), MassRows A.D A.F A.γ →
    ∀ (k : ℕ) (u : Option (Fin k) → Fin A.n → ℝ), A.SignedJointColumns u →
    (∀ t, 0 ≤ realMat A.D *ᵥ u t) →
    ∀ G : Fin k → Fin k → Prop, (∀ i j, G i j → G j i) →
    (∀ i j, i ≠ j → ∃ r,
      (∀ a, -(A.F *ᵥ u (some a)) r = if a = i ∨ a = j then 2/3 else -(1/3)) ∧
      -(A.F *ᵥ u none) r = if G i j then 2/3 else -(1/3)) →
    (k = 4 → (∀ i, ∃ r,
      (∀ a, -(A.F *ᵥ u (some a)) r = if a = i then 2/3 else -(1/3)) ∧
      -(A.F *ᵥ u none) r = 2/3) →
      (∀ a b, a ≠ b → ¬ G a b) ∨ FullStar G) ∧
    (5 ≤ k → (∀ i, ∃ j, i ≠ j ∧ G i j) → FullStar G ∨ DoubleStar G)

end GroupOptimization.TrimodularIP

module

public import TrimodularChallenges.Mass

/-! # Marked positions in a TU kernel · Lemmas 5.4 and 5.5 -/

@[expose] public section
noncomputable section
namespace GroupOptimization.TrimodularIP

open Matrix Circuits Finset
open scoped Classical

/-- Positive circuits are the primitive extreme rays of the nonnegative
kernel. An edge may be witnessed by any real vector of that cone. -/
def FourMutuallyAdjacent : Prop :=
  ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ] (T : Matrix ρ ι ℤ) (M : Finset ι),
    T.IsTotallyUnimodular →
    (∀ q, Circuit (null T) q → 0 ≤ q →
      (M.filter fun i ↦ q i ≠ 0).card ≠ 1 ∧ (M.filter fun i ↦ q i ≠ 0).card ≠ 4) →
    ∀ S ⊆ M, (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ∃ x ∈ null T, 0 ≤ x ∧ ∀ k ∈ M, x k ≠ 0 ↔ k = i ∨ k = j) → S.card ≤ 3

/-- Ambient real rows represent linear forms. Integrality and congruence
are required only on the kernel lattice. The factors 90 have been cleared. -/
def TUMarkSelection : Prop :=
  ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ] (A : Matrix ρ ι ℤ) (J : Finset ι)
    (g h : ι → ℝ), A.IsTotallyUnimodular →
    (∀ z : ι → ℤ, realVec z ∈ null A → ∃ a b : ℤ,
      g ⬝ᵥ realVec z = (a : ℝ) ∧ h ⬝ᵥ realVec z = (b : ℝ) ∧ (3 : ℤ) ∣ a - b) →
    (∀ x ∈ null A, 0 ≤ x → 0 ≤ g ⬝ᵥ x) →
    (∀ q, Circuit (null A) q → 0 ≤ q → ∃ a : ℤ,
      g ⬝ᵥ realVec q = (a : ℝ) ∧ (a % 3 = 0 ∨ a % 3 = 1)) →
    (∀ q, Circuit (null A) q → |h ⬝ᵥ realVec q| ≤ 3) →
    (∀ q, Circuit (null A) q → 0 ≤ q → (∃ i ∈ J, q i ≠ 0) → g ⬝ᵥ realVec q ≠ 1) →
    (∀ j : ℤ, j = 1 ∨ j = 2 → ∀ T ⊆ J,
      (∀ x ∈ null A, 0 ≤ x → (j : ℝ) * ∑ i ∈ T, x i ≤ g ⬝ᵥ x) →
      ∃ P ⊆ T, (if j = 1 then T.card else ⌊(T.card : ℝ) ^ ((1:ℝ)/3)⌋₊) ≤ 90 * P.card ∧
        ∀ x ∈ null A, 0 ≤ x → ((j : ℝ) + 1) * ∑ i ∈ P, x i ≤ g ⬝ᵥ x) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → (∀ x ∈ null A, 0 ≤ x → ε * ∑ i ∈ J, x i ≤ g ⬝ᵥ x) →
      ∃ P ⊆ J, ⌊(ε * J.card / 90) ^ ((1:ℝ)/3)⌋₊ ≤ 90 * P.card ∧
        ∀ x ∈ null A, 0 ≤ x → 3 * ∑ i ∈ P, x i ≤ g ⬝ᵥ x)

end GroupOptimization.TrimodularIP

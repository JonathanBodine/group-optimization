module

public import TrimodularChallenges.Positions

/-! # Corollary 5.6 · Positions used by a nearly minimizing form -/

@[expose] public section
noncomputable section
namespace GroupOptimization.TrimodularIP

open Matrix Circuits Finset
open scoped Classical

/-- Integral rows nonnegative on the cone and congruent to the given row. -/
def HeightCandidate {ι : Type} {n : ℕ} (D : Matrix ι (Fin n) ℤ)
    (γ f : Fin n → ℤ) : Prop :=
  (∀ y, 0 ≤ realMat D *ᵥ y → 0 ≤ realVec f ⬝ᵥ y) ∧
    ∀ z : Fin n → ℤ, (3 : ℤ) ∣ f ⬝ᵥ z - γ ⬝ᵥ z

/-- The three bounds depend respectively on (M, η), on M alone and on
B alone. The last applies to all the sites whose lifts use a given row,
without first choosing a near-minimizer. No global minimum over charts
or exclusion of all integral targets in the slab is required here. -/
def NearMinimizingPositions : Prop :=
  ∃ (general : ℝ → ℝ → ℕ) (sites forced : ℝ → ℕ),
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}
    (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (γ Y H : Fin n → ℤ) (B : ℝ),
    MassRows D F γ →
    (∀ r, PrimitiveExtremeRay D r → ¬ TargetResidue γ r) →
    1 ≤ B → (∀ i, 1 ≤ (D *ᵥ Y) i ∧ ((D *ᵥ Y) i : ℝ) ≤ B) →
    HeightCandidate D γ H →
    (∀ c, HeightCandidate D γ c → H ⬝ᵥ Y ≤ c ⬝ᵥ Y) →
    (∀ (M : ℝ) (f : Fin n → ℤ), HeightCandidate D H f →
      (((f - H) ⬝ᵥ Y : ℤ) : ℝ) ≤ M →
      ∀ J : Finset ι,
      (∀ r, PrimitiveExtremeRay D r → (∃ i ∈ J, (D *ᵥ r) i ≠ 0) → f ⬝ᵥ r ≠ 1) →
      (∀ η : ℝ, 0 < η →
        (∀ r, PrimitiveExtremeRay D r → (∃ i ∈ J, (D *ᵥ r) i ≠ 0) →
          η * (∑ i ∈ J, ((D *ᵥ r) i : ℝ)) ≤ (f ⬝ᵥ r : ℤ)) →
        J.card ≤ general M η) ∧
      (∀ I : Finset ι, H = ∑ i ∈ I, D.row i → J ⊆ I →
        (∀ r, PrimitiveExtremeRay D r → (∃ i ∈ J, (D *ᵥ r) i ≠ 0) →
          (1/4 : ℝ) * (H ⬝ᵥ r : ℤ) ≤ (f ⬝ᵥ r : ℤ)) →
        J.card ≤ sites M)) ∧
    (∀ I : Finset ι, H = ∑ i ∈ I, D.row i → ∀ d : ι,
      (I.filter fun i ↦ ∀ r, PrimitiveExtremeRay D r → (D *ᵥ r) i = 1 →
        (∀ j ∈ I, j ≠ i → (D *ᵥ r) j = 0) → (D *ᵥ r) d ≠ 0).card ≤ forced B)

end GroupOptimization.TrimodularIP

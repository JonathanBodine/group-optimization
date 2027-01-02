module

public import TrimodularChallenges.Positions

/-! # Rounding, real packings and position deletion · Lemmas 8.1–8.3 -/

@[expose] public section
noncomputable section
namespace GroupOptimization.TrimodularIP

open Matrix Circuits

/-- Lemma 8.1. A finite distribution with mean 6u. Every listed value
satisfies the support and discrepancy requirements. -/
def SixfoldRounding : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}
    (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (γ : Fin n → ℤ),
    MassRows D F γ → ∀ u, 0 ≤ realMat D *ᵥ u →
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (V : Ω → Fin n → ℤ),
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      ∑ i, p i • realVec (V i) = (6 : ℝ) • u ∧
      ∀ i, OnSupportFace D u (realVec (V i)) ∧
        ∀ j, |(stacked D F *ᵥ (realVec (V i) - (6 : ℝ) • u)) j| ≤ 6

/-- Lemma 8.2. A single witness R to Theorem 5.1 works for all instances.
The query z is allowed in the enlarged region. The coefficient identity
and the constraints on h are local to the support face of s. -/
def FormOnPacking : Prop :=
  ∃ R : ℕ, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}
    (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (γ : Fin n → ℤ),
    MassRows D F γ → IntegralWeightBound D F γ R ∧
    ∀ (L h : (Fin n → ℝ) →ₗ[ℝ] ℝ) (z s : Fin n → ℝ) (a b : ℝ),
      ConePrice D L → NoCheapTarget D F γ L →
      0 ≤ realMat D *ᵥ z → (∀ j, |(stacked D F *ᵥ z) j| ≤ 2) → L z ≤ 2 →
      0 ≤ realMat D *ᵥ s → realMat D *ᵥ s ≤ realMat D *ᵥ z →
      0 < a → 0 < b → (∀ y, OnSupportFace D s y → 0 ≤ h y) →
      (∀ r, PrimitiveExtremeRay D r → OnSupportFace D s (realVec r) →
        (¬ Charged γ r → h (realVec r) = 0) ∧ (Charged γ r → h (realVec r) ≤ b)) →
      (∃ c : ι ⊕ κ → ℝ, ∑ i, |c i| ≤ a ∧
        ∀ y, OnSupportFace D s y → h y = c ⬝ᵥ (stacked D F *ᵥ y)) →
      h s ≤ 100 / 6 * (b * R + 6 * a)

/-- Lemma 8.3. V only has to satisfy nonnegativity on the old rows.
The displayed sums evaluate the correcting form ψ. -/
def PositionDeletion : Prop :=
  ∀ {ι : Type} [Fintype ι] {n : ℕ} (D : Matrix ι (Fin n) ℤ),
    D.IsTotallyUnimodular → HasIdentityRows D →
    ∀ (old : Finset ι) (V : Fin n → ℝ) (φ : Fin n → ℤ) (β : ι → ℝ),
      (∀ i ∈ old, 0 ≤ (realMat D *ᵥ V) i) → (∀ i ∈ old, 0 ≤ β i) →
      (∀ y, 0 ≤ realMat D *ᵥ y →
        0 ≤ realVec φ ⬝ᵥ y + ∑ i ∈ old, β i * (realMat D *ᵥ y) i) →
      ∃ S ⊆ old, (∀ y, 0 ≤ realMat D *ᵥ y → (∀ i ∈ S, (realMat D *ᵥ y) i = 0) →
        0 ≤ realVec φ ⬝ᵥ y) ∧
        ∑ i ∈ S, (realMat D *ᵥ V) i ≤ ∑ i ∈ old, β i * (realMat D *ᵥ V) i

end GroupOptimization.TrimodularIP

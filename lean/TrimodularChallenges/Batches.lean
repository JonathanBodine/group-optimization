module

public import TrimodularChallenges.Gains
public import TrimodularChallenges.Positions

/-! # Lemma 8.9 · Dyadic batched rounding -/

@[expose] public section

noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Matrix

/-- Every nonempty list of eligible rays admits a good sublist. The
height test is on the whole support face of the selected sum in K. -/
def GoodBatchExtraction {ι : Type} {n : ℕ} (D : Matrix ι (Fin n) ℤ) (I : Set ι)
    (L H : (Fin n → ℝ) →ₗ[ℝ] ℝ) (q ε c : ℝ) : Prop :=
  ∀ s : Multiset (Fin n → ℤ), 0 < s.card →
    (∀ r ∈ s, PrimitiveExtremeRay D r ∧ (∀ i ∈ I, (realMat D *ᵥ realVec r) i = 0) ∧
      H (realVec r) = q ∧ L (realVec r) ≤ ε) →
    ∃ b ≤ s, 0 < b.card ∧
      c * Real.sqrt ((s.card : ℝ) * Real.log (2 * s.card)) ≤ b.card ∧
      ∀ r, PrimitiveExtremeRay D r → OnSupportFace D (realVec b.sum) (realVec r) →
        H (realVec r) = 0 ∨ H (realVec r) = q

/-- R is the integral bound of Theorem 5.1. The real packing bound
depends only on R, the extraction constant and the threshold. Only
the extraction hypothesis restricts individual losses to at most ε. -/
def BatchedRounding : Prop :=
  ∀ (R : ℕ) (c ε : ℝ), 0 < c → 0 < ε → ε ≤ 1 →
    ∃ B : ℝ, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}
      (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (γ : Fin n → ℤ)
      (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) (z : Fin n → ℝ),
      MassData D F γ L z → IntegralWeightBound D F γ R →
      ∀ (j : κ) (I : Set ι) (H : (Fin n → ℝ) →ₗ[ℝ] ℝ) (q : ℝ),
        ((q = 1 ∧ ∀ x, H x = 3 * (F *ᵥ x) j) ∨
          (q = 2 ∧ ∀ x, H x = -(3 * (F *ᵥ x) j))) →
        (∀ x, 0 ≤ realMat D *ᵥ x → (∀ i ∈ I, (realMat D *ᵥ x) i = 0) → 0 ≤ H x) →
        GoodBatchExtraction D I L H q ε c →
        ∀ {τ : Type} [Fintype τ] (r : τ → Fin n → ℤ) (w : τ → ℝ),
          0 ≤ w → realMat D *ᵥ (∑ i, w i • realVec (r i)) ≤ realMat D *ᵥ z →
          (∀ i, 0 < w i → PrimitiveExtremeRay D (r i) ∧
            (∀ k ∈ I, (realMat D *ᵥ realVec (r i)) k = 0) ∧ H (realVec (r i)) = q) →
          ∑ i, w i ≤ B

end GroupOptimization.TrimodularIP

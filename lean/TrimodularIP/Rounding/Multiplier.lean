import TrimodularIP.Rounding.PriceReduction

/-! # The simultaneous price adjustment of Lemma 8.4 -/

noncomputable section

namespace GroupOptimization.TrimodularIP.Marked

open Finset

variable {ι κ : Type} [Fintype κ]

/-- The price c + (λX − s)/M₁ from Lemma 8.4 with M₁ = 10⁶. The index
type records all copies of a mark separately. -/
def adjusted (X : κ → ι) (c : (ι → ℝ) →ₗ[ℝ] ℝ) (a : κ → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ :=
  c - ∑ k, ((1 - a k) / 10^6) • (LinearMap.proj (X k) : (ι → ℝ) →ₗ[ℝ] ℝ)

theorem adjusted_apply (X : κ → ι) (c : (ι → ℝ) →ₗ[ℝ] ℝ) (a : κ → ℝ) (x : ι → ℝ) :
    adjusted X c a x = c x - ∑ k, ((1 - a k) / 10^6) * x (X k) := by
  simp [adjusted, LinearMap.sum_apply]

theorem adjusted_one (X : κ → ι) (c : (ι → ℝ) →ₗ[ℝ] ℝ) :
    adjusted X c 1 = c := by
  ext x
  simp [adjusted_apply]

end GroupOptimization.TrimodularIP.Marked

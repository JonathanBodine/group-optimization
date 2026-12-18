import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic

/-! Bounds on the intermediate coefficients and integer rows during LLL size reduction. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Lattice

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A quotient of positive bounded integral Gram determinants controls a Gram–Schmidt
length and its reciprocal. The relation is expressed without division. -/
theorem gram_length_and_inverse_le {g A D K : ℝ} (hg : 0 < g) (hA : 1 ≤ A)
    (hD : 1 ≤ D) (hAK : A ≤ K) (hDK : D ≤ K) (hGram : g^2 * D = A) :
    g ≤ K ∧ g⁻¹ ≤ K := by
  have hK : 1 ≤ K := hA.trans hAK
  have hKpos : 0 ≤ K := by linarith
  have hgsq : g ^ 2 ≤ K := by
    have h := mul_le_mul_of_nonneg_left hD (sq_nonneg g)
    nlinarith
  have hKsq : K ≤ K ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hK hKpos]
  have hgK : 1 ≤ (g*K)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hDK (sq_nonneg g),
      mul_le_mul_of_nonneg_left hKsq (sq_nonneg g)]
  constructor
  · nlinarith [sq_nonneg (g-K)]
  · rw [inv_le_iff_one_le_mul₀ hg]
    by_contra! h
    have hn := mul_nonneg hg.le hKpos
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1 + g*K by linarith)]

/-- A Gram–Schmidt coefficient is bounded by the row norm times the reciprocal
orthogonal length. This estimate also applies to tie-breaking choices in native reduction. -/
theorem gramCoefficient_bound (x w : E) {K : ℝ} (hK : 0 ≤ K) (hw : ‖w‖⁻¹ ≤ K) :
    |inner ℝ w x / ‖w‖ ^ 2| ≤ K * ‖x‖ := by
  let μ := inner ℝ w x / ‖w‖ ^ 2
  change |μ| ≤ _
  by_cases h : w = 0
  · simp [μ, h, mul_nonneg hK (norm_nonneg x)]
  have hn := norm_pos_iff.mpr h
  rw [show |μ| = |inner ℝ w x| / ‖w‖ ^ 2 from by simp [μ, abs_div]]
  calc
    _ ≤ (‖w‖ * ‖x‖) / ‖w‖ ^ 2 :=
      div_le_div_of_nonneg_right (abs_real_inner_le_norm w x) (sq_nonneg _)
    _ = ‖w‖⁻¹ * ‖x‖ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hw (norm_nonneg x)

theorem nearbyIntegerCoefficient_bound (x w : E) (r : ℤ) {K : ℝ}
    (hK : 0 ≤ K) (hw : ‖w‖⁻¹ ≤ K)
    (hr : |inner ℝ w x / ‖w‖ ^ 2 - (r : ℝ)| ≤ 1 / 2) :
    |(r : ℝ)| ≤ K * ‖x‖ + 1 := by
  let μ := inner ℝ w x / ‖w‖ ^ 2
  calc
    |(r : ℝ)| = |μ - (μ - r)| := by ring_nf
    _ ≤ |μ| + |μ - r| := abs_sub ..
    _ ≤ K * ‖x‖ + 1 := add_le_add (gramCoefficient_bound x w hK hw) (hr.trans (by norm_num))

theorem sub_integer_row_growth (x b : E) (r : ℤ) {B K : ℝ} (hK : 0 ≤ K)
    (hb : ‖b‖ ≤ B) (hr : |(r : ℝ)| ≤ K * ‖x‖ + 1) :
    ‖x - (r : ℝ) • b‖ + 1 ≤ (1 + (K+1)*B) * (‖x‖+1) := by
  have h' : |(r : ℝ)| ≤ (K+1) * (‖x‖+1) := by nlinarith [norm_nonneg x]
  calc
    _ ≤ ‖x‖ + |(r : ℝ)| * ‖b‖ + 1 := by
      simpa only [norm_smul, Real.norm_eq_abs] using
        add_le_add_left (norm_sub_le x ((r : ℝ) • b)) 1
    _ ≤ ‖x‖ + (K+1) * (‖x‖+1) * B + 1 := by
      have := mul_le_mul h' hb (norm_nonneg _) (by positivity)
      linarith
    _ = _ := by ring

end Lattice
end LinearProgramming
end Optimization
end OAI

import Mathlib

/-!
# The two average-degree regimes in Lemma 8.7

Here m is the number of vertices, t the average degree, and a the
independence number. The logarithmic hypothesis is needed only above
the cube-root threshold.
-/

namespace GroupOptimization.TrimodularIP.LocalCounting

theorem via_average {m t a : ℝ} (hm : 1 ≤ m) (ht : 0 ≤ t) (ha : 1 ≤ a)
    (hd : t ≤ 2*a) (hT : m ≤ (t+1)*a) (hA : 1 < t → m * Real.log t ≤ 28 * t * a) :
    Real.sqrt (m * Real.log (2*m)) ≤ 16 * a := by
  have hm' : 0 < m := by linarith
  have ha' : 0 < a := by linarith
  have h₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (mul_nonneg hm'.le (Real.log_nonneg (by linarith))),
    Real.log_mul (by norm_num) hm'.ne']
  by_cases hl : t^3 ≤ m
  · let s := Real.exp (Real.log m / 3)
    have hs : 1 ≤ s := Real.one_le_exp_iff.mpr (div_nonneg (Real.log_nonneg hm) (by norm_num))
    have hs' : 0 < s := by linarith
    have hc : s^3 = m := by
      unfold s
      rw [← Real.exp_nat_mul]
      norm_num
      rw [show 3 * (Real.log m / 3) = Real.log m by ring,Real.exp_log hm']
    have hts : t ≤ s := by
      by_contra! h
      have : s^3 < t^3 := by gcongr
      linarith
    have hs₂ : s^2 ≤ 2*a := by
      apply le_of_mul_le_mul_left _ hs'
      linarith [mul_le_mul_of_nonneg_right (show t+1 ≤ 2*s by linarith) ha'.le]
    have hlog : Real.log 2 + Real.log m ≤ 3*s := by
      rw [← hc,Real.log_pow]
      norm_num
      linarith [Real.log_le_sub_one_of_pos hs']
    have low : m * (Real.log 2 + Real.log m) ≤ 12*a^2 := by
      apply (mul_le_mul_of_nonneg_left hlog hm'.le).trans
      rw [← hc]
      nlinarith only [mul_self_le_mul_self (sq_nonneg s) hs₂]
    linarith [sq_nonneg a]
  · have ht' : 1 < t := by
      by_contra! h
      have : t^3 ≤ (1:ℝ)^3 := by gcongr
      linarith
    have hlog : Real.log m ≤ 3 * Real.log t := by
      have h := Real.log_le_log hm' (le_of_not_ge hl)
      simpa [Real.log_pow] using h
    have hm₂ : m ≤ 3*a^2 := by
      linarith [mul_le_mul_of_nonneg_right (show t+1 ≤ 3*a by linarith) ha'.le]
    have high : m * (Real.log 2 + Real.log m) ≤ 171*a^2 := by
      linarith [mul_le_mul_of_nonneg_left (add_le_add h₂ hlog) hm'.le,
        hA ht',mul_le_mul_of_nonneg_right hd ha'.le]
    linarith [sq_nonneg a]

end GroupOptimization.TrimodularIP.LocalCounting

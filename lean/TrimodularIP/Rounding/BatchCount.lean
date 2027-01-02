import Mathlib

/-!
# Batch counts and summation over dyadic scales (lem:dyadic)

For m above a fixed threshold N depending only on c, each batch removes
at least 1000 √m entries. The potential √m / 500 + min(m,N) decreases by at
least one at each step. The square root budget telescopes over scales.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Batching

open Real

/-- The size guarantee on every batch. -/
def batchSize (c m : ℝ) := c * √(m * Real.log (2 * m))

/-- Once m exceeds this threshold the logarithmic gain is at least 1000. -/
def threshold (c : ℝ) := Real.exp ((1000 / c)^2)

/-- Two phases of counting, measured in units of one batch. -/
def potential (N m : ℝ) := √m / 500 + min m N

/-- Error allowed at scale d when aiming for final weight T. -/
def budget (T d : ℝ) := √(T * d) / 50

/-- Consecutive scales differ by a factor of two, ending at 1/T. -/
def scale (T : ℝ) (k : ℕ) := 1 / (T * 2^k)

theorem threshold_pos (c : ℝ) : 0 < threshold c := Real.exp_pos _

private theorem large_batch {c m : ℝ} (hc : 0 < c) (hm : threshold c ≤ m) :
    1000 * √m ≤ batchSize c m := by
  have hm' := (threshold_pos c).trans_le hm
  have hlog : (1000 / c)^2 ≤ Real.log (2 * m) := by
    rw [← Real.log_exp ((1000 / c)^2)]
    exact Real.log_le_log (threshold_pos c) (hm.trans (by linarith))
  have hgain : 1000 / c ≤ √(Real.log (2 * m)) := by
    exact (Real.le_sqrt (by positivity) ((sq_nonneg _).trans hlog)).mpr hlog
  unfold batchSize
  rw [Real.sqrt_mul hm'.le]
  have hl := (div_le_iff₀ hc).mp hgain
  nlinarith [mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg m)]

/-- A batch of k elements reduces the potential by at least one. -/
theorem potential_drop {c m k : ℝ} (hc : 0 < c) (hk : 1 ≤ k) (hkm : k ≤ m)
    (hsize : batchSize c m ≤ k) :
    1 + potential (threshold c) (m - k) ≤ potential (threshold c) m := by
  have hm : 0 < m := by linarith
  have hr : 0 ≤ m - k := sub_nonneg.mpr hkm
  have hrm : m - k ≤ m := by linarith
  have hle := Real.sqrt_le_sqrt hrm
  unfold potential
  by_cases h : threshold c ≤ m
  · have hlarge := (large_batch hc h).trans hsize
    have hp : 0 < √m := Real.sqrt_pos.mpr hm
    have hd : 500 ≤ √m - √(m-k) := by
      apply le_of_mul_le_mul_right _ hp
      nlinarith [Real.sq_sqrt hm.le, Real.sq_sqrt hr, sq_nonneg (√m - √(m - k))]
    linarith [min_le_min_right (threshold c) hrm]
  · rw [min_eq_left (hrm.trans (le_of_not_ge h)), min_eq_left (le_of_not_ge h)]
    linarith

theorem budget_nonneg (T d : ℝ) : 0 ≤ budget T d := by unfold budget; positivity

theorem budget_small {T d : ℝ} (h : T * d ≤ 1) : budget T d ≤ 1 / 50 := by
  unfold budget
  exact div_le_div_of_nonneg_right ((Real.sqrt_le_sqrt h).trans_eq Real.sqrt_one) (by norm_num)

/-- Summing the per-step error at the current scale increases the budget by
no more than what is available after doubling the scale. -/
theorem budget_step {T d m N : ℝ} (hT : 0 < T) (hd : 0 < d) (hm : 0 ≤ m)
    (hsmall : T * d ≤ 1) (hcap : 1000 * N ≤ T) (hsize : d * m ≤ 2 * T) :
    budget T d + d * potential N m ≤ budget T (2 * d) := by
  have htd : 0 ≤ T * d := by positivity
  have hroot : d * √m ≤ 2 * √(T * d) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hm, Real.sq_sqrt htd]
    nlinarith [mul_le_mul_of_nonneg_left hsize hd.le]
  have hN : d * min m N ≤ √(T * d) / 1000 := by
    have hle : T * d ≤ √(T * d) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt htd, sq]
      exact mul_le_of_le_one_right htd hsmall
    linarith [mul_le_mul_of_nonneg_left (min_le_right m N) hd.le,
      mul_le_mul_of_nonneg_right hcap hd.le]
  have hdouble : 13 / 10 * √(T * d) ≤ √(T * (2 * d)) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [mul_pow, Real.sq_sqrt htd, Real.sq_sqrt (by positivity)]
    nlinarith
  unfold budget potential
  linarith [Real.sqrt_nonneg (T * d)]

@[simp] theorem scale_zero (T : ℝ) : scale T 0 = 1 / T := by simp [scale]

theorem scale_double (T : ℝ) (k : ℕ) : 2 * scale T (k+1) = scale T k := by
  unfold scale
  rw [pow_succ, ← mul_assoc, div_mul_eq_div_div]
  ring

theorem scale_pos {T : ℝ} (hT : 0 < T) (k : ℕ) : 0 < scale T k := by
  unfold scale
  positivity

theorem scale_upper {T : ℝ} (hT : 0 < T) (k : ℕ) : T * scale T k ≤ 1 := by
  unfold scale
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
  exact le_mul_of_one_le_right hT.le (one_le_pow₀ (by norm_num))

theorem small_scale {T : ℝ} (hT : 1 ≤ T) (m : ℝ) : ∃ k, scale T k * m ≤ 1 := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt m (by norm_num : (1 : ℝ) < 2)
  have ht : 0 < T := by linarith
  refine ⟨k, ?_⟩
  rw [scale, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), one_mul]
  exact hk.le.trans (le_mul_of_one_le_left (by positivity) hT)

/-- At the final scale, the batch lower bound exceeds any prescribed
constant B times T, provided T was chosen sufficiently large. -/
theorem final_batch {c T m B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (hT : 1 ≤ T)
    (hm : T^2 ≤ 2 * m) (hbig : Real.exp (((B + 1) / c)^2) ≤ T) :
    T * B < batchSize c m := by
  have hT' : 0 < T := by linarith
  have hm' : 0 ≤ m := by nlinarith [sq_nonneg T]
  have hlog := Real.log_nonneg hT
  have hl : 2 * Real.log T ≤ Real.log (2 * m) := by
    have h := Real.log_le_log (pow_pos hT' 2) hm
    simpa [Real.log_pow] using h
  have hs : T * √(Real.log T) ≤ √(m * Real.log (2 * m)) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [mul_pow, Real.sq_sqrt hlog, Real.sq_sqrt (mul_nonneg hm' (by linarith))]
    linarith [mul_le_mul_of_nonneg_right hm hlog, mul_le_mul_of_nonneg_left hl hm']
  have hg : B + 1 ≤ √(Real.log T) * c := by
    rw [← div_le_iff₀ hc]
    apply (Real.le_sqrt (by positivity) hlog).mpr
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hbig
  unfold batchSize
  linarith [mul_le_mul_of_nonneg_left hg hT'.le, mul_le_mul_of_nonneg_left hs hc.le]

/-- A threshold for the contradiction argument. It is real because all
scales are measured relative to 1/T. -/
def target (c ε B : ℝ) : ℝ :=
  1000 * threshold c + (4 + 4 / ε) + Real.exp (((B + 1) / c)^2)

theorem target_bounds {c ε B : ℝ} (hε : 0 < ε) :
    1 ≤ target c ε B ∧ 1000 * threshold c ≤ target c ε B ∧
    4 + 4 / ε ≤ target c ε B ∧ Real.exp (((B + 1) / c)^2) ≤ target c ε B := by
  have h1 := threshold_pos c
  have h2 := Real.exp_pos (((B + 1) / c)^2)
  have h3 : 0 < 4 / ε := by positivity
  unfold target
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

end GroupOptimization.TrimodularIP.Batching

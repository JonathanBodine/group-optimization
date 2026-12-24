import TrimodularIP.Rounding.BatchCount

/-!
# Batch counts with the logarithmic saving of Lemma 8.9

The first term of the potential pays for all batches starting at or above
T, including one that crosses T. The second pays for the remaining batches.
The increment of the budget under doubling bounds the scale times the
number of batches, so the bounds telescope over any number of scales.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Batching

open Real

def logPotential (c T m : ℝ) :=
  2 * √m / (c * √(Real.log (2 * T))) + 2 * √(min m T) / (c * √(Real.log 2))

def logBudget (c T d : ℝ) := 18 * √(T * d) / (c * √(Real.log (2 * T)))

@[simp] theorem logPotential_zero (c T : ℝ) (hT : 1 ≤ T) : logPotential c T 0 = 0 := by
  simp [logPotential,min_eq_left (show (0:ℝ) ≤ T by linarith)]

/-- For a batch starting at or above b, twice the square root of the
remaining count drops by at least c √log(2b). -/
private theorem drop_root {c b m k : ℝ} (hc : 0 < c) (hb : 1 ≤ b)
    (hm : b ≤ m) (hk : k ≤ m) (hsize : batchSize c m ≤ k) :
    1 + 2 * √(m-k) / (c * √(Real.log (2*b))) ≤ 2 * √m / (c * √(Real.log (2*b))) := by
  have hp : 0 < m := by linarith
  have hlog : 0 < Real.log (2*b) := Real.log_pos (by linarith)
  have hden : 0 < c * √(Real.log (2*b)) := by positivity
  have hlarge : c * √(Real.log (2*b)) * √m ≤ k := by
    unfold batchSize at hsize
    rw [Real.sqrt_mul hp.le] at hsize
    rw [mul_right_comm]
    apply le_trans _ hsize
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (Real.log_le_log (by linarith) (by linarith))) (by positivity)
  have he : c * √(Real.log (2*b)) ≤ 2 * √m - 2 * √(m-k) := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hp)
    nlinarith only [hlarge, Real.sq_sqrt hp.le, Real.sq_sqrt (sub_nonneg.mpr hk),
      sq_nonneg (√m - √(m-k))]
  rw [← le_sub_iff_add_le,← sub_div,le_div_iff₀ hden,one_mul]
  exact he

theorem logPotential_drop {c T m k : ℝ} (hc : 0 < c) (hT : 1 ≤ T)
    (hk : 1 ≤ k) (hkm : k ≤ m) (hsize : batchSize c m ≤ k) :
    1 + logPotential c T (m-k) ≤ logPotential c T m := by
  have hle : m-k ≤ m := by linarith
  unfold logPotential
  by_cases h : T ≤ m
  · rw [← add_assoc]
    exact add_le_add (drop_root hc hT h hkm hsize)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (min_le_min_right T hle)) (by norm_num)) (by positivity))
  rw [min_eq_left (hle.trans (le_of_not_ge h)),min_eq_left (le_of_not_ge h),add_left_comm]
  have he := drop_root hc le_rfl (hk.trans hkm) hkm hsize
  rw [mul_one] at he
  exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt hle) (by norm_num)) (by positivity)) he

theorem logBudget_nonneg {c : ℝ} (hc : 0 < c) (T d : ℝ) :
    0 ≤ logBudget c T d := by unfold logBudget; positivity

theorem logBudget_small {c T d : ℝ} (hc : 0 < c)
    (hcap : 1000 * threshold c ≤ T) (hsmall : T*d ≤ 1) : logBudget c T d ≤ 1/50 := by
  have ht := threshold_pos c
  have hlog : (1000/c)^2 ≤ Real.log (2*T) := by
    rw [← Real.log_exp ((1000/c)^2)]
    exact Real.log_le_log ht (show threshold c ≤ 2*T by linarith)
  have hden : 1000 ≤ c * √(Real.log (2*T)) := by
    rw [mul_comm,← div_le_iff₀ hc]
    exact (Real.le_sqrt (by positivity) ((sq_nonneg _).trans hlog)).mpr hlog
  unfold logBudget
  rw [div_le_iff₀ (by linarith : 0 < c * √(Real.log (2*T)))]
  linarith [(Real.sqrt_le_sqrt hsmall).trans_eq Real.sqrt_one]

/-- Absorb the smaller phase using log(2T) ≤ T and Td ≤ 1. -/
theorem logScale_bound {c T d m : ℝ} (hc : 0 < c) (hT : 1 ≤ T) (hd : 0 < d)
    (hm : 0 ≤ m) (hsmall : T*d ≤ 1) (hsize : d*m ≤ T) :
    d * logPotential c T m ≤ 6 * √(T*d) / (c * √(Real.log (2*T))) := by
  have ht : 0 < T := by linarith
  have hl : 0 < Real.log (2*T) := Real.log_pos (by linarith)
  have h₂ : 1/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1/2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
    linarith
  have h₂' : 0 < Real.log 2 := by linarith
  have hlog : Real.log (2*T) ≤ T := by
    rw [Real.log_mul (by norm_num) ht.ne']
    linarith [Real.log_le_sub_one_of_pos ht,
      Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have ha : d * √m ≤ √(T*d) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hm,Real.sq_sqrt (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hsize hd.le]
  have hb : d * √(min m T) * √(Real.log (2*T)) ≤ 2 * √(T*d) * √(Real.log 2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (le_min hm ht.le),
      Real.sq_sqrt hl.le,Real.sq_sqrt (by positivity),Real.sq_sqrt h₂'.le]
    have hprod := mul_le_mul (min_le_right m T) hlog hl.le ht.le
    have hs := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ T*d)
    linarith only [mul_le_mul_of_nonneg_left hprod (sq_nonneg d), hs,
      mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ T*d),mul_pos ht hd]
  unfold logPotential
  rw [mul_add,← mul_div_assoc,← mul_div_assoc]
  calc
    _ ≤ 2 * √(T*d) / (c * √(Real.log (2*T))) +
        4 * √(T*d) / (c * √(Real.log (2*T))) := by
      refine add_le_add (div_le_div_of_nonneg_right (by linarith) (by positivity)) ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hb hc.le]
    _ = _ := by ring

theorem logBudget_step {c T d m : ℝ} (hc : 0 < c) (hT : 1 ≤ T)
    (hd : 0 < d) (hm : 0 ≤ m) (hsmall : T*d ≤ 1) (hsize : d*m ≤ T) :
    logBudget c T d + d * logPotential c T m ≤ logBudget c T (2*d) := by
  have ht : 0 < T := by linarith
  have hdouble : 4 * √(T*d) ≤ 3 * √(T*(2*d)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    linarith [mul_pos ht hd]
  apply (add_le_add le_rfl (logScale_bound hc hT hd hm hsmall hsize)).trans
  unfold logBudget
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end GroupOptimization.TrimodularIP.Batching

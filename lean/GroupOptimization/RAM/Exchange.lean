import GroupOptimization.RAM.Leading

/-!
# One column exchange in exact arithmetic

A single matrix-vector product supplies both the determinant ratio
and the elementary row operations for the inverse update.
-/

namespace GroupOptimization.GroupSFM.Elimination

open Matrix

variable {n : ℕ}

def exchange (H : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) (t : Fin n) :
    Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j ↦ if i = t then H t j / v t else H i j - v i * (H t j / v t)

theorem exchange_mul (H B : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) (t : Fin n) :
    exchange H v t * B = exchange (H * B) v t := by
  ext i j
  simp only [Matrix.mul_apply, exchange, Matrix.of_apply]
  by_cases h : i = t
  · simp only [ite_eq_left h, div_mul_eq_mul_div, Finset.sum_div]
  · simp only [ite_eq_right h, sub_mul, mul_assoc, div_mul_eq_mul_div, Finset.sum_div,
      Finset.mul_sum, Finset.sum_sub_distrib]

theorem exchange_pivot {v : Fin n → ℚ} {t : Fin n} (h : v t ≠ 0) :
    exchange ((1 : Matrix (Fin n) (Fin n) ℚ).updateCol t v) v t = 1 := by
  ext i j
  simp only [exchange, Matrix.of_apply]
  by_cases hj : j = t
  · subst j
    by_cases hi : i = t <;> simp [Matrix.one_apply, hi, h]
  · rw [updateCol_ne hj, updateCol_ne hj]
    by_cases hi : i = t <;> simp [Matrix.one_apply, hi, Ne.symm hj]

variable (A : Matrix (Fin n) (Fin n) ℚ) (t : Fin n)

noncomputable def direction : Fin n → ℚ := (leading A t.val)⁻¹ *ᵥ (fun i ↦ A i t)

theorem det_step (h : Regular A) :
    (leading A (t.val + 1)).det = direction A t t * (leading A t.val).det := by
  have he : leading A t.val *ᵥ direction A t = fun i ↦ A i t := by
    rw [direction, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h _ t.isLt.le)),
      one_mulVec]
  have hc : (fun i ↦ A i t) = fun i ↦ ∑ k, direction A t k • leading A t.val i k := by
    ext i
    exact (congrFun he i).symm.trans (by simp [mulVec, dotProduct, mul_comm])
  rw [leading_succ, hc, det_updateCol_sum, smul_eq_mul]

theorem pivot_ne (h : Regular A) : direction A t t ≠ 0 := by
  have hz := h (t.val + 1) t.isLt
  rw [det_step A t h] at hz
  exact left_ne_zero_of_mul hz

theorem inverse_step (h : Regular A) :
    (leading A (t.val + 1))⁻¹ = exchange ((leading A t.val)⁻¹) (direction A t) t := by
  apply inv_eq_left_inv
  rw [exchange_mul, leading_succ, mul_updateCol,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (h _ t.isLt.le))]
  exact exchange_pivot (pivot_ne A t h)

end GroupOptimization.GroupSFM.Elimination

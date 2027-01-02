import TrimodularIP.Rounding.BatchStep

/-!
# Dyadic scales and their reserves (lem:dyadic)

The loss-adjusted weight is tracked in units of ε, so the reserve never
has to be decomposed into individual terms. A telescoping error budget
bounds both overrun and deficit. The optional error parameter allows
both a coarse estimate and the logarithmic bound used with truncation.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Batching.System

open Circuits Matrix Finset
open scoped Classical

variable {ι κ : Type} [Fintype ι] {n : ℕ} (X : System ι κ n)

/-- At scale d the list contributes d times its sum. The inequality in
the position coordinates certifies that the remainder of w is in K. -/
structure Stage (T d : ℝ) (s : Rays n) (w : Fin n → ℝ) (E : ℝ := budget T d) : Prop where
  ok : X.ListOK s
  below : realMat X.D *ᵥ (d • totalVec s) ≤ realMat X.D *ᵥ w
  loss : X.L w ≤ 2
  rows : ∀ i, |(stacked X.D X.F *ᵥ w) i| ≤ 1 + 12 * E
  upper : d * s.card ≤ T + 36 * E
  lower : X.ε * (T - 1) - 2 ≤ d * X.credit s + 36 * X.ε * E

variable {X : System ι κ n} {T d c : ℝ} {s t : Rays n} {v w : Fin n → ℝ}

theorem Stage.double {E E' : ℝ} (h : X.Stage T d s w E) (hd : 0 < d)
    {e : ℝ} (hpass : X.Pass s t v e) (he : E + d * e ≤ E') :
    X.Stage T (2*d) t (w + d • (v - totalVec s)) E' where
  ok := hpass.ok
  below := by
    have hu := smul_le_smul_of_nonneg_left hpass.dominates hd.le
    have heq : (2*d) • totalVec t = d • ((2 : ℝ) • totalVec t) := by
      rw [smul_smul, mul_comm]
    rw [heq, mulVec_smul]
    apply le_trans hu
    rw [mulVec_add, mulVec_smul, mulVec_sub, smul_sub]
    have hbelow := h.below
    rw [mulVec_smul] at hbelow
    exact fun i ↦ by
      have hbi := hbelow i
      simp only [Pi.add_apply, Pi.sub_apply]
      linarith
  loss := by
    rw [map_add, map_smul, map_sub, smul_eq_mul]
    exact le_trans (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr hpass.loss))) h.loss
  rows i := by
    rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul, abs_of_pos hd]
    linarith [h.rows i, mul_le_mul_of_nonneg_left (hpass.rows i) hd.le]
  upper := by linarith [h.upper, mul_le_mul_of_nonneg_left hpass.upper hd.le]
  lower := by
    linarith [h.lower, mul_le_mul_of_nonneg_left hpass.lower hd.le,
      mul_le_mul_of_nonneg_left he X.threshold_pos.le]

variable [Fintype κ]

/-- Traverse all scales up to 1/T. The upper bound in the invariant permits
a slight excess, which is harmless because the batch potential only needs
the list weight bounded by 2T. -/
theorem reach_last (hc : 0 < c) (hex : Extracts X.D X.I X.L X.H X.q X.ε c)
    (hT : 1 ≤ T) (hN : 1000 * threshold c ≤ T) (k : ℕ) (h : X.Stage T (scale T k) s w) :
    ∃ (s' : Rays n) (w' : Fin n → ℝ), X.Stage T (1/T) s' w' := by
  induction k generalizing s w with
  | zero => exact ⟨s, w, by rw [scale_zero] at h; exact h⟩
  | succ k ih =>
    have ht : 0 < T := by linarith
    have hd := scale_pos ht (k+1)
    have hu := scale_upper ht (k+1)
    have hsize : scale T (k+1) * s.card ≤ 2 * T := by
      linarith [h.upper, budget_small hu]
    obtain ⟨t, v, hpass⟩ := round_scale hc hex h.ok
    have hbudget := budget_step ht hd (by positivity) hu hN hsize
    have h' := h.double hd hpass hbudget
    rw [scale_double] at h'
    exact ih h'

omit [Fintype κ] in
/-- At the last scale, at least half of T² entries remain, even after
all the newly expensive entries have been removed. -/
theorem Stage.final_card (h : X.Stage T (1/T) s w) (hT : 1 ≤ T)
    (he : 4 + 4 / X.ε ≤ T) : T^2 ≤ 2 * (s.card : ℝ) := by
  have ht : 0 < T := by linarith
  have hε := X.threshold_pos
  have hbudget : budget T (1/T) ≤ 1 / 50 := by
    apply budget_small
    rw [mul_one_div, div_self ht.ne']
  have hcredit : X.credit s ≤ X.ε * s.card :=
    sub_le_self _ (X.price _ h.ok.sum.1)
  have hmin : X.ε * (T / 2) ≤ X.ε * (1/T * s.card) := by
    have htε : 4 * X.ε + 4 ≤ T * X.ε := by
      have hh := mul_le_mul_of_nonneg_right he hε.le
      rwa [add_mul, div_mul_cancel₀ _ hε.ne'] at hh
    linarith [h.lower, mul_le_mul_of_nonneg_left hbudget hε.le,
      mul_le_mul_of_nonneg_left hcredit (show 0 ≤ 1/T by positivity)]
  have hmin' := le_of_mul_le_mul_left hmin hε
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ ht] at hmin'
  linarith

end GroupOptimization.TrimodularIP.Batching.System

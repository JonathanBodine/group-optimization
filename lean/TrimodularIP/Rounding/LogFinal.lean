import TrimodularIP.Rounding.Capped

/-! # Explicit final errors in Lemma 8.9 -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.TrimodularIP.Batching.System

open Circuits Matrix Real

variable {ι κ : Type} [Fintype ι] {n : ℕ} {X : System ι κ n}
  {s : Rays n} {w : Fin n → ℝ} {c T : ℝ}

theorem log_final_budget (ht : 0 < T) (c : ℝ) :
    logBudget c T (1/T) = 18 / (c * √(Real.log (2*T))) := by
  rw [logBudget, mul_one_div, div_self ht.ne', Real.sqrt_one, mul_one]

/-- Final componentwise error, loss and lower bound on surviving weight.
They hold before any comparison of T with the extraction constant. -/
theorem Stage.log_final (h : X.Stage T (1/T) s w (logBudget c T (1/T))) (ht : 0 < T) :
    (∀ i, |(stacked X.D X.F *ᵥ w) i| ≤ 1 + 216 / (c * √(Real.log (2*T)))) ∧
      X.L w ≤ 2 ∧
      T - 1 - 2 / X.ε - 648 / (c * √(Real.log (2*T))) ≤ s.card / T := by
  have hε := X.threshold_pos
  refine ⟨fun i ↦ ?_, h.loss, ?_⟩
  · have hr := h.rows i
    rw [log_final_budget ht] at hr
    simp only [div_eq_mul_inv] at hr ⊢
    linarith
  · have hlo := h.lower
    rw [log_final_budget ht] at hlo
    have hcredit : X.credit s ≤ X.ε * s.card := sub_le_self _ (X.price _ h.ok.sum.1)
    apply le_of_mul_le_mul_left _ hε
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hε.ne']
    have hw := mul_le_mul_of_nonneg_left hcredit (show 0 ≤ 1/T by positivity)
    simp only [div_eq_mul_inv] at hlo hw ⊢
    linarith

/-- The explicit errors give the two inputs for the last extraction. -/
theorem Stage.last_estimates (h : X.Stage T (1/T) s w (logBudget c T (1/T)))
    (hc : 0 < c) (ht : 0 < T) (hN : 1000 * threshold c ≤ T) (he : 4 + 4 / X.ε ≤ T) :
    (∀ i, |(stacked X.D X.F *ᵥ w) i| ≤ 2) ∧ T^2 ≤ 2 * (s.card : ℝ) := by
  have heq : T * (1/T) = 1 := by rw [mul_one_div, div_self ht.ne']
  have hsmall := logBudget_small hc hN heq.le
  rw [log_final_budget ht] at hsmall
  obtain ⟨hrow,_,hlo⟩ := h.log_final ht
  constructor
  · intro i
    have hr := hrow i
    simp only [div_eq_mul_inv] at hsmall hr
    linarith
  · have hcard : T / 2 ≤ s.card / T := by
      apply le_trans _ hlo
      simp only [div_eq_mul_inv] at hsmall he ⊢
      linarith
    rw [le_div_iff₀ ht] at hcard
    linarith

end GroupOptimization.TrimodularIP.Batching.System

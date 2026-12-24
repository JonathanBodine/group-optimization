import TrimodularIP.Rounding.ReserveLedger
import TrimodularIP.Rounding.LogBatchStep

/-! # Iteration at a power-of-two target with logarithmic error (Lemma 8.9) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.TrimodularIP.Batching.System

open Circuits Matrix Finset
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ} {X : System ι κ n}
  {s : Rays n} {w : Fin n → ℝ} {c T : ℝ}

/-- At the start of every scale, including the final one, transfer any
excess from the preceding pass to the reserve before using the count bound. -/
theorem reach_last_accounted (hc : 0 < c) (hex : Extracts X.D X.I X.L X.H X.q X.ε c)
    (hT : 1 ≤ T) {a : ℕ} (hpow : T = 2^a) (k : ℕ)
    (h : X.Stage T (scale T k) s w (logBudget c T (scale T k))) :
    ∃ (t : Rays n) (v : Fin n → ℝ),
      X.Stage T (1/T) t v (logBudget c T (1/T)) ∧ 1/T * t.card ≤ T ∧
      ∃ paid, X.Ledger T (scale T k) s w t v paid ∧ 0 ≤ paid ∧ paid ≤ 2 / X.ε := by
  have ht : 0 < T := by linarith
  induction k generalizing s w with
  | zero =>
    rw [scale_zero] at h
    have hcap := scale_capacity a 0
    rw [← hpow,scale_zero] at hcap
    obtain ⟨t,hsub,hcard,hst,hle⟩ := h.truncate (by positivity) (logBudget_nonneg hc _ _) hcap
    rw [scale_zero]
    exact ⟨t,w,hst,hle,0,.finish (by positivity) h.ok hsub hcap hcard,le_rfl,
      div_nonneg (by norm_num) X.threshold_pos.le⟩
  | succ k ih =>
    have hd := scale_pos ht (k+1)
    have hcap := scale_capacity a (k+1)
    rw [← hpow] at hcap
    obtain ⟨t,hsub,hcard,hst,hle⟩ := h.truncate hd (logBudget_nonneg hc _ _) hcap
    obtain ⟨u,v,hpass⟩ := round_scale_log hc hT hex hst.ok
    have he := logBudget_step hc hT hd (by positivity) (scale_upper ht (k+1)) hle
    have hnext := hst.double hd hpass he
    rw [scale_double] at hnext
    obtain ⟨b,z,hb,hsize,p,hledger,_,_⟩ := ih hnext
    obtain ⟨r,rfl,rfl,hr⟩ := hpass.split
    rw [← scale_double T k] at hledger
    have hfull := Ledger.step hd h.ok hsub hcap hcard hr hpass hledger
    obtain ⟨hn,_,_,_,hp⟩ := hfull.expense_bound h hb hd ht
    exact ⟨b,z,hb,hsize,_,hfull,hn,hp⟩

/-- The last list and vector, forgetting the trajectory after checking
the expense bound for its actual newly expensive entries. -/
theorem reach_last_capped (hc : 0 < c) (hex : Extracts X.D X.I X.L X.H X.q X.ε c)
    (hT : 1 ≤ T) {a : ℕ} (hpow : T = 2^a) (k : ℕ)
    (h : X.Stage T (scale T k) s w (logBudget c T (scale T k))) :
    ∃ (t : Rays n) (v : Fin n → ℝ),
      X.Stage T (1/T) t v (logBudget c T (1/T)) ∧ 1/T * t.card ≤ T := by
  obtain ⟨t,v,hst,hle,_⟩ := reach_last_accounted hc hex hT hpow k h
  exact ⟨t,v,hst,hle⟩

omit [Fintype κ] in
/-- At the last scale the logarithmic allowance meets the fixed tolerance
used in the lower bound on the list size and in the form bound. -/
theorem Stage.last_tolerance (h : X.Stage T (1/T) s w (logBudget c T (1/T)))
    (hc : 0 < c) (ht : 0 < T) (hN : 1000 * threshold c ≤ T) :
    X.Stage T (1/T) s w := by
  have e : T * (1/T) = 1 := by rw [mul_one_div,div_self ht.ne']
  apply h.relax
  apply (logBudget_small hc hN e.le).trans
  rw [budget,e,Real.sqrt_one]

end GroupOptimization.TrimodularIP.Batching.System

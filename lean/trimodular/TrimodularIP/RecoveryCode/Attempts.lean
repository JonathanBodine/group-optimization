import TrimodularIP.RecoveryCode.History
import TrimodularIP.RecoveryCode.FixCount

/-! # Threshold queries along the adaptive trials of Theorem 3.6 -/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery.Driver

open Finset
open scoped Classical

/-- Active questions in the ordered Cramer plan at the reached parameter.
A frozen state contributes no questions. -/
def questions (D : Driver) (J : Search) (i : ℕ) : ℕ :=
  let s := D.history J i
  if s.halted then 0 else (orderedTrialPlan J.X J.w).count
    (fun p ↦ D.test p.1 J.w p.2 s.trial.val)

theorem questions_bound (D : Driver) (J : Search) {R : ℕ} (hR : 2 ≤ R) (hr : WeightBoundAt R) :
    ∑ i ∈ Finset.range (rounds J), D.questions J i ≤ Nat.clog 2 R * J.X.trialBudget J.w := by
  let S := (range (rounds J)).filter fun i ↦ (D.history J i).halted = false
  have hs : S ⊆ range (Nat.clog 2 R) := by
    intro i hi
    exact mem_range.mpr (D.live_bound J hr hR (mem_filter.mp hi).2).2.1
  have he : ∑ i ∈ S, D.questions J i = ∑ i ∈ range (rounds J), D.questions J i := by
    refine sum_subset (filter_subset _ _) ?_
    intro i hi hn
    have hh : (D.history J i).halted ≠ false := fun e ↦ hn (mem_filter.mpr ⟨hi,e⟩)
    simp [questions, Bool.eq_true_of_not_eq_false hh]
  rw [← he]
  calc
    _ ≤ ∑ _i ∈ S, J.X.trialBudget J.w := by
      refine sum_le_sum fun i hi ↦ ?_
      simp only [questions, (mem_filter.mp hi).2, Bool.false_eq_true, ite_false]
      exact (QueryPlan.count_le_depth _ _).trans (orderedTrialPlan_depth J.X J.w)
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_le_card hs).trans_eq (card_range _))

/-- Expand the count into the initial question, active bisections and
unfixed rows in the actual window when it has the Cramer endpoints. -/
theorem questions_cramer (D : Driver) (J : Search) (i : ℕ)
    (ha : J.a = -(J.X.objectiveBound J.w : ℤ))
    (hb : J.b = (J.X.objectiveBound J.w : ℤ) + 1) :
    D.questions J i =
      let s := D.history J i
      let T := s.trial.val
      let v := interval (fun z ↦ D.test J.X J.w z T) J.a J.b
      if s.halted then 0 else
        if D.test J.X J.w J.a T then
          1 + (∑ j ∈ range J.k, if (v j).2 ≤ (v j).1 + 1 then 0 else 1) +
            ∑ j : Fin J.m, if j ∈ (stage D.test J.X J.w (v J.k).1 T j.val).fixed then 0 else 1
        else 1 := by
  have hk : 2 * J.X.objectiveBound J.w + 1 ≤ 2^J.k := by
    have hw := J.win.length
    rw [ha, hb, show (J.X.objectiveBound J.w : ℤ) + 1 - (-(J.X.objectiveBound J.w : ℤ)) =
      ((2 * J.X.objectiveBound J.w + 1 : ℕ) : ℤ) by omega] at hw
    exact_mod_cast hw
  simp only [questions, ha, hb, orderedTrialPlan_count D.test J.X J.w _ hk]

end GroupOptimization.TrimodularIP.UnitBox.Recovery.Driver

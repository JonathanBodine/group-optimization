import TrimodularIP.RecoveryCode.RestartTree
import TrimodularIP.RecoveryCode.Attempts

/-! # The actual restart decisions and question counts in Theorem 3.6

The execution counter may allow more iterations than the number of trials
used. The independent decision tree stops exactly at the first accepted
answer. Counts omit the remaining frozen iterations.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery.Driver

open Finset GroupSFM.Machine
open scoped Classical

variable (D : Driver) (J : Search)

theorem orderedHistory (hm : WeightOfChargedCircuits)
    (ha : J.a = -(J.X.objectiveBound J.w : ℤ))
    (hb : J.b = (J.X.objectiveBound J.w : ℤ) + 1)
    (fuel i : ℕ) (hl : (D.history J i).halted = false) :
    let s := D.history J (i+fuel)
    let tree := orderedSeries J.X J.w fuel i
    tree.run (D.replies J) = (if s.halted then some s.data else none) ∧
      tree.count (D.replies J) = ∑ j ∈ range fuel, D.questions J (i+j) := by
  obtain ⟨R,hR,hr⟩ := hm
  induction fuel generalizing i with
  | zero => simp [orderedSeries,QueryPlan.run,QueryPlan.count,hl]
  | succ k ih =>
    let p := (J,(D.history J i).trial)
    have ht : 2^(i+1) = (D.history J i).trial.val := (D.live_bound J hr hR hl).1.symm
    have he := D.agrees p ha hb
    change ((orderedTrialPlan J.X J.w).run
      (fun u ↦ D.test u.1 J.w u.2 (D.history J i).trial.val)).map planAnswer =
        (if D.stop p then some (D.answer p) else none) at he
    have steps : D.history J (i+1) = D.active p := by
      rw [history, step, ite_eq_right (Bool.false_ne_true ∘ Eq.trans hl.symm)]
    have hq : D.questions J i =
        (orderedTrialPlan J.X J.w).count
          (fun u ↦ D.test u.1 J.w u.2 (D.history J i).trial.val) := by
      simp [questions,hl]
    dsimp only
    rw [series_run, series_count, ht, he, sum_range_succ', Nat.add_zero i, hq, Nat.add_comm
      (∑ j ∈ range k, D.questions J (i+(j+1))), show i+(k+1) = i+1+k by omega]
    have shift : ∑ j ∈ range k, D.questions J (i+(j+1)) =
        ∑ j ∈ range k, D.questions J (i+1+j) :=
      sum_congr rfl fun j _ ↦ congrArg (D.questions J) (by omega)
    rw [shift]
    by_cases hs : D.stop p = true
    · have hstop : (D.history J (i+1)).halted = true := by simp [steps,active,hs]
      have hdone (j : ℕ) : D.questions J (i+1+j) = 0 := by
        simp [questions, D.frozen J hstop, hstop]
      rw [D.frozen J hstop, hstop, steps]
      simp [active,hs,hdone]
    have hl' : (D.history J (i+1)).halted = false := by simp [steps,active,hs]
    simpa only [ite_eq_right hs, Nat.add_right_inj] using ih (i+1) hl'

/-- The tree for the given input and the counted execution agree on
the answer and the exact number of threshold questions along the run. -/
theorem counted (hm : WeightOfChargedCircuits)
    (ha : J.a = -(J.X.objectiveBound J.w : ℤ))
    (hb : J.b = (J.X.objectiveBound J.w : ℤ) + 1) :
    let s := D.history J (rounds J)
    let tree := orderedSeries J.X J.w (rounds J) 0
    tree.run (D.replies J) = some s.data ∧ J.X.reply J.w s.data ∧
      tree.count (D.replies J) = ∑ j ∈ range (rounds J), D.questions J j ∧
      ∀ R, 2 ≤ R → WeightBoundAt R →
        tree.count (D.replies J) ≤ Nat.clog 2 R *
          (1 + Nat.clog 2 (2 * J.X.objectiveBound J.w + 1) + J.m) := by
  obtain ⟨hhalt,hok⟩ := D.terminal J hm
  have hr := D.orderedHistory J hm ha hb (rounds J) 0 rfl
  simp only [Nat.zero_add,hhalt,ite_true] at hr
  exact ⟨hr.1,hok,hr.2,fun R hR hw ↦ hr.2.trans_le (by
    simpa [trialBudget] using D.questions_bound J hR hw)⟩

end GroupOptimization.TrimodularIP.UnitBox.Recovery.Driver

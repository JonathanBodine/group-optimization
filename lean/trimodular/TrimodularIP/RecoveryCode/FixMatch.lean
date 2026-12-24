import TrimodularIP.RecoveryCode.Prefix
import TrimodularIP.Algorithm.TrialPlan

/-! # Row order and threshold queries in the fixing loop of Theorem 3.6 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Circuits

variable {m n : ℕ} (q : Tester) (X : UnitBox (Fin m) n) (w : Fin n → ℤ) (t : ℤ) (T : ℕ)

/-- The first j machine steps agree with folding over the first j rows
in increasing index order, even if the threshold test gives arbitrary answers. -/
theorem stage_prefix (j : ℕ) (hj : j ≤ m) :
    stage q X w t T j =
      fixList (fun Y z k ↦ q Y w z k) t T X ((List.finRange m).take j) := by
  induction j with
  | zero => simp [stage, fixList]
  | succ j ih =>
    have h : j < (List.finRange m).length := by simpa using hj
    rw [stage_step (⟨j, hj⟩ : Fin m), List.take_succ_eq_append_getElem h]
    simp [fixList, List.foldl_append, ih (by omega)]

theorem stage_fixList :
    stage q X w t T m = fixList (fun Y z k ↦ q Y w z k) t T X (List.finRange m) := by
  rw [stage_prefix q X w t T m le_rfl, List.take_of_length_le (by simp)]

/-- One fixed tree works for all testers. Its depth is at most the row count. -/
theorem stage_plan (X : UnitBox (Fin m) n) :
    (fixListPlan X (List.finRange m)).depth ≤ m ∧
    ∀ (q : Tester) (w : Fin n → ℤ) (t : ℤ) (T : ℕ),
      (fixListPlan X (List.finRange m)).run (fun Y ↦ q Y w t T) = stage q X w t T m := by
  refine ⟨by simpa using fixListPlan_depth X (List.finRange m), fun q w t T ↦ ?_⟩
  rw [stage_fixList]
  exact fixListPlan_run X (List.finRange m) (fun Y z k ↦ q Y w z k) t T

/-- Steps 1–4 with increasing row order, as in the machine loop. -/
def orderedTrialPlan (X : UnitBox (Fin m) n) (w : Fin n → ℤ) :
    QueryPlan (UnitBox (Fin m) n × ℤ) (Option (Option (Fin n → ℤ))) :=
  .ask (X, -(X.objectiveBound w : ℤ)) fun yes ↦
    if yes then
      (X.trialValuePlan w).chain (fun z ↦ (X,z)) fun z ↦
        (fixListPlan X (List.finRange m)).chain (fun Y ↦ (Y,z)) fun Y ↦
          .done ((X.checkBits Y w z).map some)
    else .done (some none)

theorem orderedTrialPlan_run :
    (orderedTrialPlan X w).run (fun p ↦ q p.1 w p.2 T) =
      if q X w (-(X.objectiveBound w : ℤ)) T then
        let z := X.trialValue w (fun b ↦ q X w b T)
        (X.checkBits (stage q X w z T m) w z).map some
      else some none := by
  rw [orderedTrialPlan, QueryPlan.run]
  split
  · rw [QueryPlan.run_chain, trialValuePlan_run, QueryPlan.run_chain, (stage_plan X).2 q w]
    rfl
  · rfl

theorem orderedTrialPlan_depth :
    (orderedTrialPlan X w).depth ≤ X.trialBudget w := by
  rw [orderedTrialPlan, QueryPlan.depth]
  simp only [Bool.false_eq_true, ite_false, ite_true, QueryPlan.depth, max_eq_right (Nat.zero_le _)]
  unfold trialBudget
  rw [Fintype.card_fin, show 1 + Nat.clog 2 (2 * X.objectiveBound w + 1) + m =
      Nat.clog 2 (2 * X.objectiveBound w + 1) + m + 1 by omega]
  apply Nat.succ_le_succ
  refine (QueryPlan.depth_chain _ _ _ (m := m) ?_).trans
    (Nat.add_le_add (trialValuePlan_depth X w) le_rfl)
  intro z
  refine (QueryPlan.depth_chain _ _ _ (m := 0) (fun Y ↦ le_rfl)).trans ?_
  simpa using (stage_plan X).1

end GroupOptimization.TrimodularIP.UnitBox.Recovery

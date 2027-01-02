import TrimodularIP.RecoveryCode.FixMatch
import TrimodularIP.RecoveryCode.BisectMatch

/-! # Active threshold tests in one ordered trial of Theorem 3.6 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open scoped Classical

variable {m n : ℕ} (q : Tester) (X : UnitBox (Fin m) n) (w : Fin n → ℤ) (t : ℤ) (T : ℕ)

/-- Appending one row costs one test exactly when that row is still free. -/
theorem fixPlan_snoc_count (L : List (Fin m)) (j : Fin m) :
    (fixListPlan X (L ++ [j])).count (fun Y ↦ q Y w t T) =
      (fixListPlan X L).count (fun Y ↦ q Y w t T) +
        if j ∈ (fixList (fun Y z k ↦ q Y w z k) t T X L).fixed then 0 else 1 := by
  induction L generalizing X with
  | nil =>
    by_cases h : j ∈ X.fixed <;> simp [fixListPlan, fixList, QueryPlan.count, h]
  | cons i L ih =>
    rw [List.cons_append]
    have he : fixList (fun Y z k ↦ q Y w z k) t T X (i :: L) =
        fixList (fun Y z k ↦ q Y w z k) t T
          (fixNext (fun Y z k ↦ q Y w z k) t T X i) L := rfl
    rw [he, fixNext]
    simp only [fixListPlan]
    by_cases h : i ∈ X.fixed
    · simp only [ite_eq_left h]
      exact ih X
    simp only [ite_eq_right h, QueryPlan.count, ih, Nat.add_right_comm]

theorem stage_count :
    (∑ j : Fin m, if j ∈ (stage q X w t T j.val).fixed then 0 else 1) =
      (fixListPlan X (List.finRange m)).count (fun Y ↦ q Y w t T) := by
  let c (a : ℕ) : ℕ :=
    if h : a < m then if (⟨a,h⟩ : Fin m) ∈ (stage q X w t T a).fixed then 0 else 1 else 0
  have aux (k : ℕ) (hk : k ≤ m) :
      ∑ j ∈ Finset.range k, c j =
        (fixListPlan X ((List.finRange m).take k)).count (fun Y ↦ q Y w t T) := by
    induction k with
    | zero => simp [fixListPlan, QueryPlan.count]
    | succ k ih =>
      have h : k < (List.finRange m).length := by simpa using hk
      rw [Finset.sum_range_succ, ih (by omega), List.take_succ_eq_append_getElem h,
        fixPlan_snoc_count, ← stage_prefix q X w t T k (by omega)]
      simp [c, show k < m from hk]
  have h := aux m le_rfl
  rw [← Fin.sum_univ_eq_sum_range c m, List.take_of_length_le (by simp)] at h
  simpa [c] using h

/-- Initial rejection costs exactly one question. On acceptance count
only intervals of length greater than one and rows not yet fixed. -/
theorem orderedTrialPlan_count {k : ℕ} (hk : 2 * X.objectiveBound w + 1 ≤ 2^k) :
    (orderedTrialPlan X w).count (fun p ↦ q p.1 w p.2 T) =
      let B := (X.objectiveBound w : ℤ)
      let v := interval (fun z ↦ q X w z T) (-B) (B + 1)
      if q X w (-B) T then
        1 + (∑ j ∈ Finset.range k, if (v j).2 ≤ (v j).1 + 1 then 0 else 1) +
          ∑ j : Fin m, if j ∈ (stage q X w (v k).1 T j.val).fixed then 0 else 1
      else 1 := by
  dsimp only
  rw [orderedTrialPlan, QueryPlan.count]
  split
  · rw [QueryPlan.count_chain, trialValuePlan_run, QueryPlan.count_chain,
      QueryPlan.count, interval_count, bisectPlan_trialValuePlan X w hk,
      interval_trialValue X w _ hk, stage_count]
    simp only [Nat.zero_add, Nat.add_comm, Nat.add_assoc]
  · rfl

end GroupOptimization.TrimodularIP.UnitBox.Recovery

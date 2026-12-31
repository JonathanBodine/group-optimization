import GeneralDeltaChallenges.BorderBand

/-! # Adjacent and terminal readings of a band -/

namespace GroupOptimization.GeneralDeltaIP.Border

open Relations Finset

variable {R C S T : Type} [Fintype R] {n : ℕ}

private theorem total_eval (f : R → Bits C) (x : Bits (Fin n × R)) (c : C) :
    evaluate f (∑ i, slice x i) c = ∑ i, ∑ r, x (i,r) * f r c := by
  simp only [evaluate, Finset.sum_apply, slice, sum_mul]
  rw [sum_comm]

private theorem adjacent (B : Band R C S T) (x : Bits (Fin (n+1) × R)) (c : C)
    (i : Fin n) (j : Fin (n+1)) :
    (∑ r, x (j,r) * (tile B (n+1)).entry (j,r) (i.castSucc,c)) +
    (∑ r, x (j,r) * (tile B (n+1)).entry (j,r) (i.succ,c)) =
      (if j = i.castSucc then evaluate (rise B) (slice x j) c else 0) +
      (if j = i.succ then evaluate (fall B) (slice x j) c else 0) := by
  have succ : i.succ.val = i.castSucc.val + 1 := rfl
  have step : i.castSucc < i.succ := by omega
  by_cases l : j = i.castSucc
  · subst j
    simp [tile, step, step.ne, evaluate, slice, rise, mul_add, sum_add_distrib]
  by_cases r : j = i.succ
  · subst j
    simp [tile, step, step.not_gt, step.ne', evaluate, slice, fall, mul_add,
      sum_add_distrib, add_comm]
  rcases show j < i.castSucc ∨ i.succ < j by omega with h | h
  · simp [tile, l, r, h, h.trans step, CharTwo.add_self_eq_zero]
  · simp [tile, l, r, h, step.trans h, h.not_gt, (step.trans h).not_gt, CharTwo.add_self_eq_zero]

theorem difference : Difference := by
  intro R C S T _ B n x i y
  funext c
  simp only [Pi.add_apply, y, slice, evaluate, Fintype.sum_prod_type]
  rw [← sum_add_distrib]
  simp_rw [adjacent B x c i]
  rw [sum_add_distrib]
  simp [evaluate, slice]

private theorem at_last (B : Band R C S T) (x : Bits (Fin (n+1) × R)) (c : C)
    (j : Fin (n+1)) :
    (∑ r, x (j,r) * (tile B (n+1)).entry (j,r) (Fin.last n,c)) =
      (if j = Fin.last n then evaluate (rise B) (slice x j) c else 0) +
      ∑ r, x (j,r) * B.upper r c := by
  by_cases hit : j = Fin.last n
  · subst j
    simp [tile, evaluate, rise, slice, mul_add, sum_add_distrib, add_assoc, CharTwo.add_self_eq_zero]
  have lt : j < Fin.last n := lt_of_le_of_ne (Fin.le_last _) hit
  simp [tile, lt, hit]

theorem last : Last := by
  intro R C S T _ B n x
  funext c
  rw [Pi.add_apply, total_eval]
  unfold slice
  rw [evaluate, Fintype.sum_prod_type]
  simp_rw [at_last B x c]
  rw [sum_add_distrib]
  simp
  rfl

theorem total : Total := by
  intro R C S T _ B n x
  funext s
  rw [total_eval, evaluate, Fintype.sum_prod_type]
  rfl

end GroupOptimization.GeneralDeltaIP.Border

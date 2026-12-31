import GeneralDeltaChallenges.SegmentsRounds

/-! # Repeated site assignments and the three column times -/

namespace GroupOptimization.GeneralDeltaIP.Segments

open Timed PairDual

theorem common : Common := by
  intro K _ n k small f
  let assignment (u : Fin (k^(n+1)+1)) (i : Fin (n+1)) := f (i,u)
  have bound : Fintype.card (Fin (n+1) → K) < Fintype.card (Fin (k^(n+1)+1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.lt_succ_of_le (Nat.pow_le_pow_left small _)
  obtain ⟨u,v,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt assignment bound
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨u,v,lt,congrFun eq⟩
  exact ⟨v,u,gt,congrFun eq.symm⟩

theorem earlyLate : EarlyLate := by
  intro n r S T P u v lt
  refine ⟨?_,?_,?_⟩
  · rintro ⟨i,b⟩ j
    have test : decide (2*(v.val : ℤ) ≤ 2*((if b then v else u).val : ℤ) + 1) = b := by
      cases b <;> simp
      omega
    exact congrArg (reading P i j) test
  · intro i j
    have test : 2*(0 : ℤ) ≤ 2*(i.2.val : ℤ) + 1 := by omega
    simp only [rounds, table, Fin.val_zero, Nat.cast_zero, reading, decide_eq_true test,
      ite_true]
  · intro i j
    have test : ¬2*(r : ℤ) ≤ 2*(i.2.val : ℤ) + 1 := by omega
    simp only [rounds, table, Fin.val_last, reading, decide_eq_false test,
      Bool.false_eq_true, ite_false]

end GroupOptimization.GeneralDeltaIP.Segments

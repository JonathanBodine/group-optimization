import GeneralDeltaChallenges.ExteriorGroup

/-! # Grouping consecutive vertices by counting the preceding retained gaps -/

namespace GroupOptimization.GeneralDeltaIP.Exterior

open PairRepair Relations Finset Matrix

theorem groupGaps : GroupGaps := by
  intro m n u
  let lo (i : Fin (n+1)) := univ.filter fun j ↦ u j < i
  let hi (i : Fin (n+1)) := univ.filter fun j ↦ u j ≤ i
  let p (i) : Fin (m+1) := ⟨(lo i).card % (m+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  have next (i) : (p (after n i)).val = (hi i).card % (m+1) := by
    cases i using Fin.lastCases with
    | last =>
      have all : hi (Fin.last n) = univ := by
        ext j
        simp [hi, Fin.le_last]
      have empty : lo 0 = ∅ := by
        ext j
        simp [lo]
      simp [p, after, all, empty]
    | cast i =>
      have eq : lo i.succ = hi i.castSucc := by
        ext j
        simp only [lo, hi, mem_filter, mem_univ, true_and, Fin.lt_def, Fin.le_def,
          Fin.val_succ, Fin.val_castSucc]
        omega
      simp only [p, after, Fin.lastCases_castSucc, eq]
  refine ⟨p, ?_, ?_⟩
  · intro j
    have left : lo (u j) = Iio j := by
      ext l
      simp [lo]
    have right : hi (u j) = Iic j := by
      ext l
      simp [hi]
    constructor
    · apply Fin.ext
      change (lo (u j)).card % (m+1) = j.val
      rw [left, Fin.card_Iio, Nat.mod_eq_of_lt j.isLt]
    apply Fin.ext
    rw [next, right, Fin.card_Iic]
    cases j using Fin.lastCases with
    | last => simp [after]
    | cast j =>
      rw [after, Fin.lastCases_castSucc, Fin.val_castSucc, Fin.val_succ,
        Nat.mod_eq_of_lt (by omega)]
  intro i off
  have eq : lo i = hi i := by
    ext j
    simp only [lo, hi, mem_filter, mem_univ, true_and]
    exact ⟨le_of_lt, fun le ↦ lt_of_le_of_ne le (fun e ↦ off ⟨j, e⟩)⟩
  apply Fin.ext
  rw [next, ← eq]

theorem readGaps : ReadGaps := by
  intro m n u p spec x
  constructor
  · intro j
    change x (p (u j)) + x (p (after n (u j))) = x j + x (after m j)
    rw [(spec.1 j).1, (spec.1 j).2]
  intro i off
  change x (p i) + x (p (after n i)) = 0
  rw [spec.2 i off, CharTwo.add_self_eq_zero]

theorem readTable : ReadTable := by
  intro m n u p spec x z
  obtain ⟨hit, off⟩ := readGaps u p spec x
  symm
  refine Fintype.sum_of_injective u u.injective _ _ ?_ ?_
  · intro i hi
    rw [off i hi, mul_zero]
  intro j
  rw [hit j]
  rfl

end GroupOptimization.GeneralDeltaIP.Exterior

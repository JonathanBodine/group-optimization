import GeneralDeltaChallenges.BoxGrid

/-! # Quiet potentials on the exterior of a box -/

namespace GroupOptimization.GeneralDeltaIP.BoxGrid

open Grid

theorem exterior : Exterior := by
  intro I n m B f inside x quiet
  have row (i : Fin (n+1)) (out : ¬ (B.row < i.val ∧ i.val < B.row + m))
      (j : Fin (n+1)) : x (i,j) = x (i,0) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ k ih =>
      have step : x (i,k.castSucc) = x (i,k.succ) :=
        sub_eq_zero.mp (quiet (.inr (i,k)) fun hit ↦ out (inside.2 i k hit))
      exact step.symm.trans ih
  have col (j : Fin (n+1)) (out : ¬ (B.col < j.val ∧ j.val < B.col + m))
      (i : Fin (n+1)) : x (i,j) = x (0,j) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ k ih =>
      have step : x (k.castSucc,j) = x (k.succ,j) :=
        sub_eq_zero.mp (quiet (.inl (k,j)) fun hit ↦ out (inside.1 k j hit))
      exact step.symm.trans ih
  rintro ⟨i,j⟩ outside
  by_cases h : B.row < i.val ∧ i.val < B.row + m
  · have miss : ¬ (B.col < j.val ∧ j.val < B.col + m) :=
      fun hit ↦ outside ⟨h.1,h.2,hit⟩
    exact (col j miss i).trans (row 0 (by simp) j)
  exact (row i h j).trans (col 0 (by simp) i)

end GroupOptimization.GeneralDeltaIP.BoxGrid

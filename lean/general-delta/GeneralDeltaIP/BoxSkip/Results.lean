import GeneralDeltaChallenges.BoxJump

/-! # Passing an omitted row by a jump across it -/

namespace GroupOptimization.GeneralDeltaIP.BoxGrid

theorem skip : Skip := by
  intro n S x _ next jump
  have along (i j : Fin (n+1)) (le : i ≤ j)
      (clean : ∀ u, i ≤ u → u ≤ j → u ∉ S) : x i = x j := by
    induction j using Fin.induction with
    | zero => exact congrArg x (le_antisymm le (Fin.zero_le i))
    | succ k ih =>
      by_cases eq : i = k.succ
      · exact congrArg x eq
      have lower : i ≤ k.castSucc := Nat.le_of_lt_succ (show i < k.succ from lt_of_le_of_ne le eq)
      exact (ih lower (fun u h h' ↦ clean u h (h'.trans Fin.castSucc_lt_succ.le))).trans
        (next _ _ (clean _ lower Fin.castSucc_lt_succ.le) (clean _ le le_rfl) rfl)
  intro u hu
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    cases u using Fin.cases with
    | zero => rfl
    | succ k =>
      by_cases bad : k.castSucc ∈ S
      · obtain ⟨i,j,lt,gt,eq,only⟩ := jump _ bad
        have hi : i ∉ S := fun h ↦ lt.ne (only i h le_rfl (lt.trans gt).le)
        have before : i < k.succ := lt.trans Fin.castSucc_lt_succ
        have right := along k.succ j (show k.val + 1 ≤ j.val from gt) (by
          intro u lo up h
          exact (Fin.castSucc_lt_succ.trans_le lo).ne' (only u h (before.le.trans lo) up))
        exact right.trans (eq.symm.trans (ih i before hi))
      exact (next _ _ bad hu rfl).symm.trans (ih _ Fin.castSucc_lt_succ bad)

end GroupOptimization.GeneralDeltaIP.BoxGrid

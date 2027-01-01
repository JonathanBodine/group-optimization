import GeneralDeltaChallenges.AstraRegularPins
import GeneralDeltaIP.RepairPredict.Results

/-! # The prediction bound for an arbitrary maximizing set of rows -/

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Pins
open Function Relations PairRepair
open scoped Classical

theorem predictions : Predictions := by
  intro I J _ _ f T C R A B twin best j hj y hy z hz a b
  let D := C \ (A ∪ B)
  by_cases small : size D (f j - y) ≤ 1
  · exact .inl small
  obtain ⟨i,hit,hi⟩ : (support (f j - y) ∩ D).Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp
      (show 0 < size D (f j - y) from Nat.zero_lt_of_lt (lt_of_not_ge small))
  right
  -- A second error away from i would extend both squares simultaneously.
  have sub : support (f j - z) ∩ D ⊆ {i} := by
    rintro k ⟨miss,hk⟩
    by_contra ne
    have apart : Disjoint (insert i A) (insert k B) := by
      apply Set.disjoint_left.mpr
      rintro t (ti|ti) (tk|tk)
      · exact ne (tk.symm.trans ti)
      · exact hi.2 (.inr (ti ▸ tk))
      · exact hk.2 (.inl (tk ▸ ti))
      exact Set.disjoint_left.mp twin.apart ti tk
    have larger : Twin f T C (insert j R) (insert i A) (insert k B) := by
      refine ⟨Set.insert_subset hj.1 twin.sub,
        Set.insert_subset hi.1 twin.left,Set.insert_subset hk.1 twin.right,apart,?_,?_⟩
      · exact twinExtend f R A twin.first j hj.2 y hy a i (sub_ne_zero.mp hit)
      exact twinExtend f R B twin.second j hj.2 z hz b k (sub_ne_zero.mp miss)
    have le := best _ _ _ larger
    rw [Set.ncard_insert_of_notMem hj.2] at le
    exact (Nat.lt_irrefl _) le
  exact (Set.ncard_le_ncard sub).trans_eq (Set.ncard_singleton _)

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Pins

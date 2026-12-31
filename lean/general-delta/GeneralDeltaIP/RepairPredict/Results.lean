import GeneralDeltaChallenges.RepairPredict
import GeneralDeltaIP.RepairChart.Results

/-! # Extending disjoint column bases at two distinct prediction errors -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Module Function Relations
open scoped Classical

theorem twinExtend : TwinExtend := by
  intro I J _ _ f R A sq j out y hy matchA i miss
  let V := rows f (insert j R)
  have sub : rows f R ≤ V := Submodule.span_mono (Set.image_mono (Set.subset_insert _ _))
  have mem : f j ∈ V := Submodule.subset_span ⟨j,Set.mem_insert _ _,rfl⟩
  have pivot : f j i - y i = 1 :=
    (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ (sub_ne_zero.mpr miss)
  -- The residual row vanishes at all old columns and is one at the new column.
  have free : onto V (insert i A) := by
    intro x
    obtain ⟨z,hz,read⟩ := sq.1.2 x
    refine ⟨z + (x i - z i) • (f j - y),V.add_mem (sub hz)
      (V.smul_mem _ (V.sub_mem mem (sub hy))),?_⟩
    rintro k (rfl|hk)
    · simp [pivot]
    simp [matchA k hk,read k hk]
  have card : (insert i A).ncard = (insert j R).ncard := by
    have nmem : i ∉ A := fun hi ↦ miss (matchA i hi)
    rw [Set.ncard_insert_of_notMem nmem,Set.ncard_insert_of_notMem out,
      ← (rankRules _ _).2.1.mp sq.1.2,(rankRules _ _).1.mp sq.1.1,sq.2]
  have full := ((rankRules V _).2.1.mp free).trans card
  have high : finrank (ZMod 2) V ≤ (insert j R).ncard :=
    (finrank_span_le_ncard _ (Set.toFinite _)).trans Set.ncard_image_le
  have eq := le_antisymm (show (insert j R).ncard ≤ finrank (ZMod 2) V from
    full.symm.le.trans (Submodule.finrank_map_le _ _)) high
  exact ⟨⟨(rankRules _ _).1.mpr (full.trans eq),free⟩,eq.symm⟩

theorem twoPredictions : TwoPredictions := by
  intro I J _ _ f T C
  let F := {R | ∃ A B, Twin f T C R A B}
  have empty : Square f ∅ ∅ := by
    unfold Square rows
    rw [Set.image_empty,Submodule.span_empty,finrank_bot,Set.ncard_empty]
    exact ⟨⟨fun _ h _ ↦ h,fun _ ↦ ⟨0,Submodule.zero_mem _,by simp⟩⟩,rfl⟩
  have start : ∅ ∈ F := ⟨∅,∅,Set.empty_subset _,Set.empty_subset _,Set.empty_subset _,
    Set.disjoint_empty _,empty,empty⟩
  obtain ⟨R,⟨A,B,twin⟩,best⟩ := Set.exists_max_image F Set.ncard F.toFinite ⟨_,start⟩
  refine ⟨R,A,B,twin,?_⟩
  intro j hj
  obtain ⟨y,hy,readA⟩ := twin.first.1.2 (f j)
  obtain ⟨z,hz,readB⟩ := twin.second.1.2 (f j)
  have a := fun i hi ↦ (readA i hi).symm
  have b := fun i hi ↦ (readB i hi).symm
  let D := C \ (A ∪ B)
  by_cases small : size D (f j - y) ≤ 1
  · exact ⟨y,hy,.inl ⟨a,small⟩⟩
  obtain ⟨i,hit,hi⟩ : (support (f j - y) ∩ D).Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp
      (show 0 < size D (f j - y) from Nat.zero_lt_of_lt (lt_of_not_ge small))
  refine ⟨z,hz,.inr ⟨b,?_⟩⟩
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
    have larger : insert j R ∈ F := by
      refine ⟨insert i A,insert k B,Set.insert_subset hj.1 twin.sub,
        Set.insert_subset hi.1 twin.left,Set.insert_subset hk.1 twin.right,apart,?_,?_⟩
      · exact twinExtend f R A twin.first j hj.2 y hy a i (sub_ne_zero.mp hit)
      exact twinExtend f R B twin.second j hj.2 z hz b k (sub_ne_zero.mp miss)
    have le := best _ larger
    rw [Set.ncard_insert_of_notMem hj.2] at le
    exact (Nat.lt_irrefl _) le
  exact (Set.ncard_le_ncard sub).trans_eq (Set.ncard_singleton _)

end GroupOptimization.GeneralDeltaIP.PairRepair

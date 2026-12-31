import GeneralDeltaChallenges.RepairRecover
import GeneralDeltaIP.RepairBasics.Results
import GeneralDeltaIP.RepairChart.Results
import GeneralDeltaIP.RepairThree.Results
import GeneralDeltaIP.RepairPins.Results

/-! # Recovering a witness from a lift and its projection kernel -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations Block Module
open scoped Classical

/-- The lift gives a complementary summand even after pins on the observed shore. -/
theorem liftSplit : LiftSplit := by
  rintro I _ U V K H ⟨sub, detect, matchK⟩ inside
  have sum : center U H = center U K ⊔ center V H := by
    refine le_antisymm ?_ (sup_le (cut_sub le_rfl inside) (cut_sub sub Set.Subset.rfl))
    intro x hx
    obtain ⟨mem, zero⟩ := mem_cut.mp hx
    obtain ⟨y, hy, agree⟩ := matchK x mem
    exact Submodule.mem_sup.mpr ⟨x-y, mem_cut.mpr ⟨U.sub_mem mem (sub hy),
      fun i hi ↦ sub_eq_zero.mpr (agree i hi)⟩, y,
      mem_cut.mpr ⟨hy, fun i hi ↦ (agree i (inside hi)).symm.trans (zero i hi)⟩,
      sub_add_cancel _ _⟩
  have common : center U K ⊓ center V H = ⊥ := by
    apply eq_bot_iff.mpr
    rintro x ⟨hx, hy⟩
    exact detect x (cut_le _ _ hy) (mem_cut.mp hx).2
  have rank := Submodule.finrank_sup_add_finrank_inf_eq (center U K) (center V H)
  rw [common, finrank_bot, add_zero, ← sum] at rank
  exact ⟨sum, rank⟩

/-- The first list determines the kernel summand without seeing any live
lift coordinates. The second then determines the pinned lift. -/
theorem combineLists : CombineLists := by
  rintro I _ L W O D ⟨A, sepA, infoA⟩ ⟨B, sepB, infoB⟩
  refine ⟨fun i ↦ A i ∪ (B i ∩ live W), ?_, ?_⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro x (hi|hi) (hj|hj)
    · exact Set.disjoint_left.mp (sepA ne) hi hj
    · exact ((infoA i).1 hi).2 hj.2
    · exact ((infoA j).1 hj).2 hi.2
    exact Set.disjoint_left.mp (sepB ne) hi.1 hj.1
  intro i
  refine ⟨Set.union_subset ((infoA i).1.trans Set.sdiff_subset)
    (Set.inter_subset_left.trans (infoB i).1), ?_⟩
  intro z hz zero
  obtain ⟨sum, pins⟩ := mem_cut.mp hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp sum
  have vanish : x = 0 := by
    apply (infoA i).2 x hx
    intro j hj
    have off : y j = 0 := by_contra fun nz ↦ ((infoA i).1 hj).2 ⟨y, hy, nz⟩
    simpa only [Pi.add_apply, off, add_zero] using zero j (.inl hj)
  rw [vanish, zero_add] at pins zero ⊢
  apply (infoB i).2 y (mem_cut.mpr ⟨hy, pins⟩)
  intro j hj
  by_contra nz
  exact nz (zero j (.inr ⟨hj, y, hy, nz⟩))

theorem recoverWitness : RecoverWitness := by
  intro I _ U V O K H D u lift few wide
  obtain ⟨sum, rank⟩ := liftSplit U V K H lift few.valid.1
  have three : Three (center U K) (O \ live (center V H)) := by
    apply (wideThree_of_basis chartOn _ _ _ wide).more
    exact fun _ hi ↦ ⟨hi.1, fun mem ↦ hi.2 ⟨mem, hi.1⟩⟩
  have both := combineLists _ _ _ _ three few.valid.2.2.1
  rw [← sum] at both
  refine ⟨_, ⟨H ∪ D, (cut_union ..).symm⟩, both, (threeLarge _ _ both).lower (by decide), ?_⟩
  have free := freePins V O K u H D few
  have larger : onto (center U H) D := by
    intro y
    obtain ⟨x, hx, agree⟩ := free y
    exact ⟨x, cut_sub lift.1 Set.Subset.rfl hx, agree⟩
  have smallRank := (rankRules (center V H) D).2.2
  have fullRank := (rankRules (center U H) D).2.2
  rw [(rankRules _ _).2.1.mp free, few.valid.2.2.2] at smallRank
  rw [(rankRules _ _).2.1.mp larger, rank, ← smallRank] at fullRank
  exact Nat.add_left_cancel (fullRank.trans (by ac_rfl))

end GroupOptimization.GeneralDeltaIP.PairRepair

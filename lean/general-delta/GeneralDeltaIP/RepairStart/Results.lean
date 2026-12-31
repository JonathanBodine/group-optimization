import GeneralDeltaChallenges.RepairLift
import GeneralDeltaIP.RepairChart.Results
import GeneralDeltaIP.RepairUnits.Results
import GeneralDeltaIP.RepairBasics.Results

/-! # Lifting a frame of the projected space by short words -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Module Relations Binary Block
open scoped Classical

theorem frameExists : FrameExists := by
  intro I _ U K
  obtain ⟨B,sub,_,span,ind⟩ := Grid.rank_extend U ∅ K
  have zero := (rankRules U ∅).2.1.mp (fun _ ↦ ⟨0,U.zero_mem,by simp⟩)
  simp only [Set.empty_union] at span ind
  unfold Mark.rk at span ind
  rw [zero,Set.ncard_empty,zero_add] at ind
  refine ⟨B,sub,(rankRules U B).2.1.mpr ind,?_⟩
  symm
  apply Submodule.eq_of_le_of_finrank_le (cut_sub le_rfl sub)
  have left := (rankRules U B).2.2
  have right := (rankRules U K).2.2
  rw [span] at left
  exact (Nat.add_left_cancel (left.trans right.symm)).le

private theorem frame_eq {I : Type} {U : Space I} {K B : Set I} {x y : Bits I}
    (h : Frame U K B) (hx : x ∈ U) (hy : y ∈ U) (eq : ∀ i ∈ B, x i = y i) :
    ∀ i ∈ K, x i = y i := by
  have mem : x - y ∈ center U B :=
    mem_cut.mpr ⟨U.sub_mem hx hy,fun i hi ↦ sub_eq_zero.mpr (eq i hi)⟩
  rw [h.2.2] at mem
  exact fun i hi ↦ sub_eq_zero.mp ((mem_cut.mp mem).2 i hi)

theorem frameAtom : FrameAtom := by
  intro I _ U K B h i hi x rel
  have one : x i = 1 := by simp [rel.2 i hi]
  refine ⟨rel.1,fun z ↦ one_ne_zero (one.symm.trans (z i (h.1 hi))),?_⟩
  intro y hy nz sub
  have off (j) (hj : j ∈ B) (ne : j ≠ i) : y j = 0 :=
    by_contra fun n ↦ (sub ⟨n,h.1 hj⟩).1 ((rel.2 j hj).trans (ite_eq_right ne))
  have hit : y i ≠ 0 := by
    intro zero
    apply nz
    suffices y ∈ center U B by
      rw [h.2.2] at this
      exact (mem_cut.mp this).2
    apply mem_cut.mpr
    refine ⟨hy,fun j hj ↦ ?_⟩
    by_cases eq : j = i
    · rwa [eq]
    exact off j hj eq
  apply frame_eq h hy rel.1
  intro j hj
  by_cases eq : j = i
  · rw [eq,one]
    exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hit
  rw [rel.2 j hj,ite_eq_right eq,off j hj eq]

theorem startLift : StartLift := by
  intro I _ U O K m reps
  obtain ⟨B,h⟩ := frameExists U K
  have units (i : B) : ∃ x, release U B i.val x ∧ size O x ≤ m := by
    obtain ⟨z,hz,val⟩ := (onUnits U B).mp h.2.1 i i.property
    obtain ⟨x,hx,read,small⟩ := reps z (frameAtom U K B h _ i.property z ⟨hz,val⟩)
    exact ⟨x,⟨hx,fun j hj ↦ (read j (h.1 hj)).symm.trans (val j hj)⟩,small⟩
  choose x rel small using units
  let V : Space I := Submodule.span (ZMod 2) (Set.range x)
  have sub : V ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (rel i).1
  have mem (i : B) : x i ∈ V := Submodule.subset_span (Set.mem_range_self i)
  have free : onto V B := (onUnits V B).mpr fun i hi ↦
    ⟨_,mem ⟨i,hi⟩,(rel ⟨i,hi⟩).2⟩
  have detect : sees V B := by
    apply (rankRules V B).1.mpr
    refine le_antisymm (Submodule.finrank_map_le _ _) ?_
    rw [(rankRules V B).2.1.mp free]
    apply (finrank_span_le_ncard _ (Set.toFinite _)).trans
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_surjective (Set.rangeFactorization _) Set.rangeFactorization_surjective
  refine ⟨V,⟨sub,detect.more h.1,?_⟩,B,h.1,⟨detect,free⟩,?_⟩
  · intro z hz
    obtain ⟨y,hy,eq⟩ := free z
    exact ⟨y,hy,frame_eq h hz (sub hy) (fun i hi ↦ (eq i hi).symm)⟩
  intro i hi y hy
  have same : y = x ⟨i,hi⟩ := detect.agree hy.1 (mem ⟨i,hi⟩) fun j hj ↦
    (hy.2 j hj).trans ((rel ⟨i,hi⟩).2 j hj).symm
  rw [same]
  exact small _

end GroupOptimization.GeneralDeltaIP.PairRepair

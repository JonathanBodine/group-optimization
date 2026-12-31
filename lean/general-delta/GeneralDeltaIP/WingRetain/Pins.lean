import GeneralDeltaChallenges.WingRebuild
import GeneralDeltaIP.WingExtend.Between
import GeneralDeltaIP.WingCost.Basic
import GeneralDeltaIP.BlockClear.Pins
import GeneralDeltaIP.BlockChoose.Results

/-! # Clearing the private coordinates of deleted blocks

A singleton fiber has no private slot in a three-connected space.
Consequently every original slot off the deleted and pinned shores
can be accounted for by the surviving groups and wings.
-/

namespace GroupOptimization.GeneralDeltaIP.Wing.Retain

open Binary Block Module
open scoped Classical

variable {ι C : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {p : ι → C} {I J Y Z R : Set ι}

theorem size_of_pin [Fintype ι] (hc : ThreeConnected B) (hp : Pivots B p I)
    {i : ι} (hi : i ∈ I) : 2 ≤ Nat.card (fiber p (p i)) := by
  let D := fiber p (p i)
  have pos : 0 < Nat.card ↥(D ∩ I) := by
    rw [Nat.card_coe_set_eq]
    exact (Set.ncard_pos (D ∩ I).toFinite).mpr ⟨i,rfl,hi⟩
  rw [(hp (p i)).card] at pos
  change 0 < finrank (ZMod 2) (sectionSpace B D) at pos
  have total := Set.ncard_add_ncard_compl D
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card (α := ι)] at total
  have upper := (project B D).finrank_le
  rw [finrank_pi,← Nat.card_eq_fintype_card] at upper
  have := cutOrder_add_finrank_sectionSpace B D
  have := hc.1
  have := hc.2 D
  change 2 ≤ Nat.card D
  omega

theorem cleared [Fintype C] (hp : Pivots B p I) (whole : Whole p Y)
    (yz : Disjoint Y Z) (yj : Disjoint Y J)
    (cover : ∀ i ∈ I, i ∉ Y → i ∉ Z → i ∉ J → i ∈ R) :
    center (chop B Y Z) (J ∪ (I ∩ R)) =
      keep (center (center B I) (Z ∪ J)) Yᶜ := by
  ext x
  rw [mem_center_iff,mem_keep_iff]
  constructor
  · rintro ⟨hx,pins⟩
    obtain ⟨y,hy,hz,rfl⟩ := mem_chop.mp hx
    obtain ⟨z,hzB,supp,eq⟩ := hp.clear_on whole y
    have out (i) (hi : i ∉ Y) : z i = 0 := by_contra fun ne ↦ hi (supp ne)
    have fixed (i) (hi : i ∉ Y) (hm : i ∈ J ∪ (I ∩ R)) : y i = 0 :=
      (Set.indicator_of_mem hi y).symm.trans (pins i hm)
    have both (i) (hi : i ∈ Z ∪ J) : (y - z) i = 0 := by
      rcases hi with hz' | hj
      · exact sub_eq_zero.mpr ((hz i hz').trans
          (out i (fun h ↦ Set.disjoint_left.mp yz h hz')).symm)
      have h : i ∉ Y := fun h ↦ Set.disjoint_left.mp yj h hj
      exact sub_eq_zero.mpr ((fixed i h (.inl hj)).trans (out i h).symm)
    refine ⟨y - z,mem_center_iff.mpr ⟨mem_center_iff.mpr ⟨B.sub_mem hy hzB,?_⟩,both⟩,?_⟩
    · intro i hi
      by_cases inside : i ∈ Y
      · exact sub_eq_zero.mpr (eq i ⟨inside,hi⟩).symm
      by_cases hit : i ∈ Z ∪ J
      · exact both i hit
      have mem := cover i hi inside (fun h ↦ hit (.inl h)) (fun h ↦ hit (.inr h))
      exact sub_eq_zero.mpr ((fixed i inside (.inr ⟨hi,mem⟩)).trans (out i inside).symm)
    funext i
    by_cases inside : i ∈ Y
    · simp [inside]
    simp [inside,out i inside]
  rintro ⟨y,hy,rfl⟩
  obtain ⟨hc,fixed⟩ := mem_center_iff.mp hy
  obtain ⟨hb,slots⟩ := mem_center_iff.mp hc
  refine ⟨mem_chop.mpr ⟨y,hb,fun i hi ↦ fixed i (.inl hi),rfl⟩,?_⟩
  intro i hi
  have zero : y i = 0 := hi.elim (fun h ↦ fixed i (.inr h)) (fun h ↦ slots i h.1)
  simp [Set.indicator,zero]

end GroupOptimization.GeneralDeltaIP.Wing.Retain

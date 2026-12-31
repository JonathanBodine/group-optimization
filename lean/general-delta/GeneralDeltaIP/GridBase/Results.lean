import GeneralDeltaIP.GridBase.Basic

/-! # Equal fully linked terminals extend to two bases with the same complement -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {S T X Y J C A B : Set E}
    {g h k n : ℕ}

theorem commonBasis : CommonBasis := by
  intro E _ U S T off card linked
  obtain ⟨J,link,high⟩ := maximumLink U S T _ off linked
  have boundS := Capacity.card U S
  have boundT := Capacity.card U T
  have ind := link.ind
  have left := link.left
  have right := link.right
  have a := Outside.pin_rank U J S
  have b := Outside.pin_rank U J T
  have c := Outside.pin_rank U J (S ∪ T)
  have ls : S ∪ J ⊆ S ∪ T ∪ J := Set.union_subset_union_left _ Set.subset_union_left
  have rs : T ∪ J ⊆ S ∪ T ∪ J := Set.union_subset_union_left _ Set.subset_union_right
  have lo := Linking.mono U ls
  have ro := Linking.mono U rs
  have sum := Capacity.subadd (center U J) S T
  unfold capacity overlap at high
  have ht : rk U (S ∪ T ∪ J) = S.ncard + J.ncard := by omega
  obtain ⟨C,_,dis,whole,add⟩ := rank_extend U (S ∪ T ∪ J) Set.univ
  rw [Set.union_univ,rank_univ] at whole
  have l := rank_gain U C ls
  have r := rank_gain U C rs
  have lmax := Linking.mono U (Set.union_subset_union_left C ls)
  have rmax := Linking.mono U (Set.union_subset_union_left C rs)
  have dl := dis.mono_left ls
  have dr := dis.mono_left rs
  obtain ⟨sj,tj⟩ := Set.disjoint_union_left.mp link.off
  refine ⟨J ∪ C,Set.disjoint_union_right.mpr ⟨link.off,dis.mono_left Set.subset_union_left⟩,?_⟩
  rw [← Set.union_assoc,← Set.union_assoc T,Set.ncard_union_eq dl,Set.ncard_union_eq dr,
    Set.ncard_union_eq sj,Set.ncard_union_eq tj]
  omega

end GroupOptimization.GeneralDeltaIP.Grid

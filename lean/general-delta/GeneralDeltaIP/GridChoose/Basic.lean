import GeneralDeltaChallenges.GridPairColumns
import GeneralDeltaIP.GridOrdered.Basic
import GeneralDeltaIP.GridPrune.Results

/-! # Extracting columns by contracting a relative basis

Complete the span of the terminals with a subset of the linking labels.
All remaining labels are then in that span. Independence at either
endpoint survives contracting the chosen subset.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations Mark Block
open scoped Classical

namespace ColumnChoice

variable {E : Type} [Fintype E] {U : Space E} {B L J : Set E}

theorem independent (ind : rk U J = J.ncard) (sub : B ⊆ J) (inc : L ⊆ J \ B) :
    rk (center U B) L = L.ncard := by
  have dis : Disjoint L B := Set.disjoint_left.mpr fun _ h ↦ (inc h).2
  have joint := Capacity.sub_ind ind (Set.union_subset (inc.trans Set.sdiff_subset) sub)
  rw [Set.ncard_union_eq dis,← Outside.pin_rank,Capacity.sub_ind ind sub] at joint
  exact Nat.add_right_cancel joint

end ColumnChoice

theorem chooseColumns : ChooseColumns := by
  intro E _ U Y C D J c off many first last
  obtain ⟨B,sub,_,span,add⟩ := rank_extend U Y J
  have skew : overlap U B Y = 0 := by
    rw [overlap_comm,overlap_zero_iff]
    have := Capacity.card U B
    have := Capacity.subadd U Y B
    omega
  have enough : c ≤ (J \ B).ncard := by
    have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard J B
    rw [Set.inter_eq_right.mpr sub] at count
    have rank := Outside.pin_rank U Y J
    rw [Set.union_comm] at rank
    unfold nullity at many
    omega
  obtain ⟨L,inc,size⟩ := Set.exists_subset_card_eq enough
  have lj := inc.trans Set.sdiff_subset
  refine ⟨B,sub,L,lj,skew,size,off.mono_right lj,?_,?_,?_⟩
  · rw [hull_center]
    intro i hi
    change rk U (insert i (Y ∪ B)) = rk U (Y ∪ B)
    have inside : insert i (Y ∪ B) ⊆ Y ∪ J :=
      Set.insert_subset (.inr (lj hi)) (Set.union_subset_union_right _ sub)
    exact le_antisymm ((Linking.mono U inside).trans_eq span.symm)
      (Linking.mono U (Set.subset_insert _ _))
  · rw [← center_union,Set.union_comm B,center_union]
    exact ColumnChoice.independent first sub inc
  · rw [← center_union,Set.union_comm B,center_union]
    exact ColumnChoice.independent last sub inc

end GroupOptimization.GeneralDeltaIP.Grid

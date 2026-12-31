import GeneralDeltaChallenges.GridPrepare
import GeneralDeltaIP.GridFree.Results
import GeneralDeltaIP.GridDepend.Basic
import GeneralDeltaIP.GridPrune.Results

/-! # Restoring cleared positions as free coordinates

Freeing pinned labels adds exactly one dimension for each newly free
position on a shore. These contributions cancel in the cut order.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] (U : Space E)

theorem free_union (D B : Set E) : free U (D ∪ B) = free (free U D) B := by
  simp only [free,dual_dual,center_union]

namespace Clearing

theorem membership {x : Bits E} {D : Set E} :
    x ∈ free U D ↔ ∃ y ∈ U, ∀ i ∉ D, y i = x i := by
  rw [free,PanelDuality.dual_center,dual_dual]

theorem commute {J D : Set E} (dis : Disjoint J D) :
    center (free U D) J = free (center U J) D := by
  ext x
  rw [Wing.mem_center_iff,membership,membership]
  constructor
  · rintro ⟨⟨y,hy,same⟩,zero⟩
    refine ⟨y,Wing.mem_center_iff.mpr ⟨hy,?_⟩,same⟩
    intro i hi
    exact (same i (Set.disjoint_left.mp dis hi)).trans (zero i hi)
  rintro ⟨y,hy,same⟩
  obtain ⟨mem,zero⟩ := Wing.mem_center_iff.mp hy
  refine ⟨⟨y,mem,same⟩,fun i hi ↦ ?_⟩
  exact (same i (Set.disjoint_left.mp dis hi)).symm.trans (zero i hi)

theorem rank (J D S : Set E) :
    rk (cleared U J D) S = rk (free (center U J) D) S + ((J \ D) ∩ S).ncard := by
  have join : (S \ (J ∪ D)) ∪ J = (S \ D) ∪ J := by
    ext i
    simp only [Set.mem_union,Set.mem_sdiff]
    tauto
  have same : rk (center U J) (S \ (J ∪ D)) = rk (center U J) (S \ D) := by
    apply Nat.add_right_cancel (m := rk U J)
    rw [Outside.pin_rank,Outside.pin_rank,join]
  have split : S ∩ (J ∪ D) = (S ∩ D) ∪ (J \ D) ∩ S := by
    ext i
    simp only [Set.mem_union,Set.mem_sdiff,Set.mem_inter_iff]
    tauto
  have dis : Disjoint (S ∩ D) ((J \ D) ∩ S) := Set.disjoint_left.mpr fun _ l r ↦ r.1.2 l.2
  rw [cleared,freeRank,freeRank,same,split,Set.ncard_union_eq dis,add_assoc]

theorem order (J D S : Set E) :
    cutOrder (cleared U J D) S = cutOrder (free (center U J) D) S := by
  have cut (V : Space E) : cutOrder V S + rk V Set.univ = rk V S + rk V Sᶜ := by
    rw [rank_univ]
    exact cutOrder_add_finrank V S
  have left := cut (cleared U J D)
  rw [rank,rank,rank,Set.inter_univ] at left
  have right := cut (free (center U J) D)
  have split := Set.ncard_inter_add_ncard_sdiff_eq_ncard (J \ D) S
  rw [Set.sdiff_eq (J \ D)] at split
  omega

theorem coloop {D : Set E} {e : E} (mem : e ∈ D) :
    rk (free U D) {e}ᶜ < rk (free U D) Set.univ := by
  have strict : {e}ᶜ ∩ D ⊂ (Set.univ ∩ D) :=
    ⟨Set.inter_subset_inter_left D (Set.subset_univ _),
      fun le ↦ (le ⟨Set.mem_univ e,mem⟩).1 rfl⟩
  rw [freeRank,freeRank]
  exact Nat.add_lt_add_of_le_of_lt
    (Linking.mono U (fun _ m ↦ ⟨Set.mem_univ _,m.2⟩)) (Set.ncard_lt_ncard strict)

end Clearing

theorem clearLaws : ClearLaws :=
  fun U J D ↦ ⟨Clearing.commute U,Clearing.order U J D,fun _ mem ↦ Clearing.coloop _ mem⟩

end GroupOptimization.GeneralDeltaIP.Grid

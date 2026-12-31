import GeneralDeltaChallenges.TangleClosure
import GeneralDeltaIP.Binary.CutOrder

/-! # Submodularity from kernels of restriction

Pinning a union intersects the two pinned spaces. Pinning the
intersection retains their sum. Rank-nullity therefore makes projection
rank submodular, and adding this inequality on both shores gives the
cut inequality.
-/

namespace GroupOptimization.GeneralDeltaIP.Binary

open Module

variable {K ι : Type} [Field K] [Fintype ι] (U : Submodule K (ι → K)) (X Y : Set ι)

theorem finrank_project_submodular :
    finrank K (project U (X ∪ Y)) + finrank K (project U (X ∩ Y)) ≤
      finrank K (project U X) + finrank K (project U Y) := by
  classical
  let Z := fun S : Set ι ↦ U ⊓ LinearMap.ker (restrictCoords K S)
  have rank (S : Set ι) : finrank K (project U S) + finrank K (Z S) = finrank K U :=
    finrank_map_add_finrank_inf_ker U (restrictCoords K S)
  have anti : Antitone Z := by
    intro S T h x hx
    exact ⟨hx.1,LinearMap.mem_ker.mpr (funext fun i ↦
      congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,h i.property⟩)⟩
  have join : Z X ⊔ Z Y ≤ Z (X ∩ Y) :=
    sup_le (anti Set.inter_subset_left) (anti Set.inter_subset_right)
  have meet : Z X ⊓ Z Y ≤ Z (X ∪ Y) := by
    intro x hx
    refine ⟨hx.1.1,LinearMap.mem_ker.mpr ?_⟩
    funext i
    rcases i.property with hi | hi
    · exact congrFun (LinearMap.mem_ker.mp hx.1.2) ⟨i,hi⟩
    exact congrFun (LinearMap.mem_ker.mp hx.2.2) ⟨i,hi⟩
  have := Submodule.finrank_mono join
  have := Submodule.finrank_mono meet
  have := Submodule.finrank_sup_add_finrank_inf_eq (Z X) (Z Y)
  have := rank X
  have := rank Y
  have := rank (X ∪ Y)
  have := rank (X ∩ Y)
  omega

theorem cutOrder_submodular :
    cutOrder U (X ∪ Y) + cutOrder U (X ∩ Y) ≤ cutOrder U X + cutOrder U Y := by
  have := finrank_project_submodular U X Y
  have opp := finrank_project_submodular U Xᶜ Yᶜ
  rw [← Set.compl_inter, ← Set.compl_union] at opp
  have := cutOrder_add_finrank U X
  have := cutOrder_add_finrank U Y
  have := cutOrder_add_finrank U (X ∪ Y)
  have := cutOrder_add_finrank U (X ∩ Y)
  omega

theorem cutOrder_posimodular :
    cutOrder U (X \ Y) + cutOrder U (Y \ X) ≤ cutOrder U X + cutOrder U Y := by
  have h := cutOrder_submodular U X Yᶜ
  rw [← cutOrder_compl U (X ∪ Yᶜ), Set.compl_union, compl_compl, cutOrder_compl U Y,
    Set.inter_comm Xᶜ Y, add_comm] at h
  exact h

theorem cutOrder_union_le : cutOrder U (X ∪ Y) ≤ cutOrder U X + cutOrder U Y :=
  (Nat.le_add_right ..).trans (cutOrder_submodular U X Y)

theorem cutOrder_inter_le : cutOrder U (X ∩ Y) ≤ cutOrder U X + cutOrder U Y :=
  (Nat.le_add_left ..).trans (cutOrder_submodular U X Y)

theorem cutOrder_diff_le : cutOrder U (X \ Y) ≤ cutOrder U X + cutOrder U Y :=
  (Nat.le_add_right ..).trans (cutOrder_posimodular U X Y)

@[simp] theorem cutOrder_empty : cutOrder U ∅ = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using cutOrder_le_card U ∅)

@[simp] theorem cutOrder_univ : cutOrder U Set.univ = 0 := by
  simpa using cutOrder_compl U ∅

theorem cutLaws : CutLaws :=
  fun U X Y ↦ ⟨cutOrder_compl U X,cutOrder_submodular U X Y,cutOrder_posimodular U X Y,
    cutOrder_union_le U X Y,cutOrder_inter_le U X Y,cutOrder_diff_le U X Y⟩

end GroupOptimization.GeneralDeltaIP.Binary

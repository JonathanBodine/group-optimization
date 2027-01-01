import GeneralDeltaIP.Paper3.WallTurn
import GeneralDeltaIP.GridCapacity.Basic

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.WallWidth

open Binary Relations Device Function Replication BlockWidth
open scoped Classical

variable {E M C : Type} {U Y : Space E} {V : Space M}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M}


open Grid Mark Module

variable [Fintype E] {S : Set E}

theorem imageCut (U : Space E) (S : Set E) (A : Set S) :
    cutOrder U (Subtype.val '' A) ≤ cutOrder (project U S) A + Sᶜ.ncard := by
  have rank (B : Set S) : finrank (ZMod 2) (project (project U S) B) =
      rk U (Subtype.val '' B) := by
    let f : B → E := fun i ↦ i.val.val
    have image : Subtype.val '' B = Set.range f := by
      ext i
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨x,hx⟩,rfl⟩
      rintro ⟨j,rfl⟩
      exact ⟨j.val,j.property,rfl⟩
    rw [rk,image,Trace.finrank_project_range,project,project,← Submodule.map_comp]
    rfl
  have sub : (Subtype.val '' A)ᶜ ⊆ (Subtype.val '' Aᶜ) ∪ Sᶜ := by
    intro i hi
    by_cases h : i ∈ S
    · exact .inl ⟨⟨i,h⟩,fun ha ↦ hi ⟨_,ha,rfl⟩,rfl⟩
    exact .inr h
  have upper := (Linking.mono U sub).trans (Capacity.subadd U _ _)
  have card := Capacity.card U Sᶜ
  have small := finrank_project_le U S
  have h := cutOrder_add_finrank (project U S) A
  rw [rank,rank] at h
  have := cutOrder_add_finrank U (Subtype.val '' A)
  unfold rk at *
  linarith!

theorem imageTree (U : Space E) (S : Set E) {w : ℕ} {A : Set S}
    (h : Layout (project U S) w A) :
    Layout U (w + Sᶜ.ncard) (Subtype.val '' A) := by
  induction h with
  | @leaf A one low =>
    refine .leaf ?_ ((imageCut _ _ _).trans (Nat.add_le_add_right low _))
    rw [Nat.card_coe_set_eq,Set.ncard_image_of_injective _ Subtype.val_injective]
    rwa [Nat.card_coe_set_eq] at one
  | @fork A B sep _ _ low left right =>
    rw [Set.image_union]
    refine .fork ?_ left right ?_
    · apply Set.disjoint_left.mpr
      rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩
      exact Set.disjoint_left.mp sep hi (Subtype.val_injective eq ▸ hj)
    rw [← Set.image_union]
    exact (imageCut _ _ _).trans (Nat.add_le_add_right low _)

theorem delete (U : Space E) (S : Set E) :
    branchWidth U ≤ branchWidth (project U S) + Sᶜ.ncard := by
  have left := imageTree U S (branchAtMost_width (project U S))
  rw [Set.image_univ,Subtype.range_val] at left
  apply branchWidth_le_of_layout
  unfold BranchAtMost
  rw [← Set.union_compl_self S]
  refine .fork disjoint_compl_right left (small _ _ _ (Nat.le_add_left _ _)) ?_
  rw [Set.union_compl_self,cutOrder_univ]
  exact Nat.zero_le _

end GroupOptimization.GeneralDeltaIP.Paper.S3.WallWidth

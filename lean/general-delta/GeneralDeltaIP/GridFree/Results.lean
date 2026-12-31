import GeneralDeltaChallenges.GridPadded
import GeneralDeltaIP.GridCapacity.Basic

/-! # Ranks and connectivity with padded labels

A pin restricts a space by at most one dimension per label. The rank
formula for the dual converts this to deletion with independent free
coordinates in the vacated positions.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block Module
open scoped Classical

namespace Padded

variable {E : Type} [Fintype E]

theorem dual_rank (U : Space E) (S : Set E) :
    rk (dual U) S + finrank (ZMod 2) U = S.ncard + rk U Sᶜ := by
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact finrank_project_dual_add_finrank U S

theorem dimension (U : Space E) (D : Set E) :
    rk U D + finrank (ZMod 2) (center U D) = finrank (ZMod 2) U :=
  finrank_map_add_finrank_inf_ker U (restrictCoords (ZMod 2) D)

theorem loss (U : Space E) (D S : Set E) :
    cutOrder U S ≤ cutOrder (center U D) S + D.ncard := by
  have cut (V : Space E) : cutOrder V S + finrank (ZMod 2) V = rk V S + rk V Sᶜ :=
    cutOrder_add_finrank V S
  have l := Linking.mono U (show S ⊆ S ∪ D from Set.subset_union_left)
  have r := Linking.mono U (show Sᶜ ⊆ Sᶜ ∪ D from Set.subset_union_left)
  rw [← Outside.pin_rank] at l r
  have dim := dimension U D
  have size := Capacity.card U D
  rw [← @Nat.add_le_add_iff_right _ _ (finrank (ZMod 2) U),cut U,← dim,
    add_comm (rk U D),← add_assoc,add_right_comm (cutOrder (center U D) S),
    cut (center U D)]
  omega

end Padded

theorem freeRank : FreeRank := by
  intro E _ U D S
  have read := Padded.dual_rank (center (dual U) D) S
  have dim := Padded.dimension (dual U) D
  have pin := Outside.pin_rank (dual U) D Sᶜ
  have eq : (S \ D)ᶜ = Sᶜ ∪ D := by ext; simp; tauto
  have dualRank := Padded.dual_rank (dual U) (S \ D)
  rw [dual_dual,eq] at dualRank
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard S D
  have total := congrArg (fun r ↦ r + rk (dual U) D) read
  rw [add_assoc,add_assoc,add_comm _ (rk (dual U) D),dim,pin] at total
  unfold free
  omega

theorem linkLoss : LinkLoss := by
  intro E _ U S T D k h
  constructor
  · intro A sub dis
    exact Nat.sub_le_iff_le_add.mpr ((h A sub dis).trans (Padded.loss U D A))
  intro A sub dis
  have bound := Padded.loss (dual U) D A
  rw [cutOrder_dual] at bound
  rw [free,cutOrder_dual]
  exact Nat.sub_le_iff_le_add.mpr ((h A sub dis).trans bound)

theorem outward : Outward := by
  intro E _ U S T D k h A sub dis
  have bound := h A sub dis
  rw [free,cutOrder_dual] at bound
  exact (bound.trans (Capacity.cut_pin (dual U) D A)).trans_eq (cutOrder_dual U A)

end GroupOptimization.GeneralDeltaIP.Grid

import GeneralDeltaChallenges.GridSample
import GeneralDeltaIP.GridLong.Component
import GeneralDeltaIP.GridPrune.Results
import GeneralDeltaIP.GridOrdered.Basic
import GeneralDeltaIP.GridCapacity.Results

/-! # Buying a small cut by a bounded number of deletions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {A B D Y S : Set E}

theorem basis_off (U : Space E) (D Y : Set E) :
    ∃ S ⊆ Yᶜ, Disjoint D S ∧ rk (center U D) S = S.ncard ∧
      rk (center U D) S = rk (center U D) Yᶜ := by
  obtain ⟨S,sub,off,span,add⟩ := rank_extend U D Yᶜ
  have x := Outside.pin_rank U D S
  have y := Outside.pin_rank U D Yᶜ
  rw [Set.union_comm] at x y
  exact ⟨S,sub,off,by omega,by omega⟩

theorem price_of_ind (U : Space E) (Y : Set E) (ind : rk U S = S.ncard) :
    nullity (center U Y) S = overlap U S Y := by
  have := Outside.pin_rank U Y S
  have := Capacity.subadd U S Y
  unfold nullity overlap
  omega

theorem basis_price (sub : S ⊆ Yᶜ) (rank : rk U S = rk U Yᶜ) :
    overlap U S Y = cutOrder U Y := by
  have up := rank_gain U Y sub
  have le := Linking.mono U (show S ∪ Y ⊆ Yᶜ ∪ Y from Set.union_subset_union sub Set.Subset.rfl)
  rw [← rank_cut,overlap_comm U Y Yᶜ]
  have eq : rk U (S ∪ Y) = rk U (Yᶜ ∪ Y) := by omega
  rw [overlap,overlap,eq,rank]

theorem seal_identity (U : Space E) (sub : B ⊆ Yᶜ) (ind : rk U B = B.ncard) :
    cutOrder (center U B) Y + nullity (center U Y) B = cutOrder U Y := by
  rw [price_of_ind U Y ind,← rank_cut,← rank_cut U,overlap_comm _ Y,overlap_comm U Y,
    overlap_pin,Set.union_eq_self_of_subset_left sub]

theorem sealCut : Seal := by
  intro E _ U D Y d h trim _
  let V := center (dual U) D
  obtain ⟨S,sub,off,ind,span⟩ := basis_off (dual U) D Y
  have sep : Disjoint (D ∪ Y) S :=
    Set.disjoint_union_left.mpr ⟨off,Set.disjoint_left.mpr fun _ y s ↦ sub s y⟩
  obtain ⟨B,bs,small,keep⟩ := trim (D ∪ Y) S sep
  rw [center_union,price_of_ind _ Y ind,basis_price sub span] at small keep
  have bound : cutOrder V Y ≤ Y.ncard :=
    (cutOrder_le_finrank_project V Y).trans (Capacity.card V Y)
  refine ⟨B,sep.mono_right bs,small.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by decide : 1 ≤ 2) bound)),?_⟩
  rw [free,cutOrder_dual,center_union]
  have eq := seal_identity V (bs.trans sub) (Capacity.sub_ind ind bs)
  change cutOrder (center V B) Y ≤ d
  change cutOrder V Y ≤ nullity (center V Y) B + d at keep
  omega

end GroupOptimization.GeneralDeltaIP.Grid

import GeneralDeltaChallenges.TrackNetSubsets
import GeneralDeltaIP.TrackNetRemove.Results

/-! # Packing in all subcollections of tracks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

theorem inSubsets_of_gather (collect : Gather) : InSubsets := by
  intro f s t
  induction t with
  | zero =>
    refine ⟨0,?_⟩
    intro R C S T K _ n A L U _ size _ a inside
    have le := (Set.ncard_le_ncard (Set.singleton_subset_iff.mpr inside)).trans size
    rw [Set.ncard_singleton] at le
    omega
  | succ t ih =>
    obtain ⟨b,prev⟩ := ih
    obtain ⟨r,detBound⟩ := collect f s b
    refine ⟨r+1,?_⟩
    intro R C S T K _ n A L U small size lim a inside i
    let W := U \ {a}
    have away : a ∉ W := fun h ↦ h.2 rfl
    have eq : insert a W = U := by ext x; simp [W]; grind
    have drop : W.ncard ≤ t := by
      have le := size
      rw [← eq,Set.ncard_insert_of_notMem away] at le
      omega
    have cap := prev L W small drop lim
    rw [← eq]
    intro k D hd
    exact omitDirect L W a i away (fun P hp ↦ detBound L W a i P small away lim cap hp) D hd

theorem packing_of_subsets (bound : InSubsets) : Packing := by
  intro f s
  obtain ⟨b,cap⟩ := bound f s s
  refine ⟨b,?_⟩
  intro R C S T K _ _ n A L size lim U
  exact cap L U size ((Set.ncard_le_card U).trans (by rwa [Nat.card_eq_fintype_card])) lim

end GroupOptimization.GeneralDeltaIP.TrackNet

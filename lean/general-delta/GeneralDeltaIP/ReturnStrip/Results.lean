import GeneralDeltaChallenges.ReturnPlace
import GeneralDeltaIP.LinkagePrepare.Results
import GeneralDeltaIP.ReturnCut.Results

/-! # Returning strip observations to the original exterior -/

namespace GroupOptimization.GeneralDeltaIP.ReturnTest

open Exterior Strip
open scoped Classical

theorem stripTests : StripTests := by
  intro s
  obtain ⟨w,prep⟩ := Linkage.prepare (s + (s+1))
  refine ⟨w,?_⟩
  intro E I _ n k m e price a b p S T h
  rcases h with fan | ⟨disk,ring⟩
  · refine Or.inl ⟨0,?_⟩
    intro D _ J _ q inj _ size C card
    have small : Fintype.card ↥(insert (0 : Fin (n+1)) C) ≤ s+1 := by
      rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
      exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right card 1)
    obtain ⟨A,B,dis,off,get⟩ := fan q (merge 0 C) D inj size small
    obtain ⟨P,sub,same,_,cut⟩ := prep (restrictTo (merge 0 C) T) D A B q
      (Nat.add_le_add size small) dis off
    rw [← same]
    convert returnFan price T (merge 0 C) D A B P q inj off (get P sub cut) using 2
  · refine Or.inr ⟨disk,?_⟩
    intro D _ J _ q inj _ size l i bound v spec
    have small : Fintype.card (Fin (l+1)) ≤ s+1 := by
      rw [Fintype.card_fin]
      exact Nat.add_le_add_right bound 1
    obtain ⟨A,B,dis,off,get⟩ := ring q v D inj size small
    obtain ⟨P,sub,same,_,cut⟩ := prep (restrictTo v T) D A B q
      (Nat.add_le_add size small) dis off
    rw [← same]
    exact returnDisk price T i v D A B P q spec inj off (get P sub cut)

end GroupOptimization.GeneralDeltaIP.ReturnTest

import GeneralDeltaChallenges.TerminalMax
import GeneralDeltaIP.TerminalInterface.Project
import GeneralDeltaIP.TerminalDelete.Basic

/-! # Choosing a maximal large side and bookkeeping for restoring it -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Module
open scoped Classical

theorem findMax : FindMax := by
  intro K _ _ _ S Q fail
  unfold Short at fail
  push Not at fail
  obtain ⟨X,Y,B,cut,ne⟩ := fail
  have large : 5 ≤ rk (lin X) := by
    by_contra! low
    exact cut.outside (Submodule.eq_of_le_of_finrank_le
      (show B ≤ lin X from cut.meet.le.trans inf_le_left)
      (show rk (lin X) ≤ rk B by rw [show rk B = 3 from cut.rank]; omega)).ge
  let F := {U : Set K | ∃ V R, Split S U V Q R ∧ 5 ≤ rk (lin U)}
  obtain ⟨U,⟨V,R,h,size⟩,best⟩ :=
    Set.exists_max_image F Set.ncard F.toFinite ⟨X,Y,B,cut,large⟩
  refine ⟨U,V,R,h,size,?_⟩
  intro A D P other sub
  have big : 5 ≤ rk (lin A) := size.trans (Submodule.finrank_mono (Submodule.span_mono sub))
  exact (Set.eq_of_subset_of_ncard_le sub (best A ⟨D,P,other,big⟩)).ge

namespace Maximal

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {S X Y : Set K} {Q B P R : Submodule (ZMod 2) K}

theorem mono (le : P ≤ R) : rk P ≤ rk R := Submodule.finrank_mono le

theorem balance (cut : MaxCut S X Y Q B) :
    rk (whole S Q) + 3 = rk (lin X) + rk (whole Y Q) := by
  have h := Deletion.cut Q cut.sub cut.rest
  rw [← cut.meet, show rk B = 3 from cut.rank] at h
  exact h

theorem join (cut : MaxCut S X Y Q B) (P : Submodule (ZMod 2) K) :
    rk (lin X ⊔ P) + rk (P ⊓ B) ≤ rk (lin X) + rk P := by
  have h : rk (lin X ⊔ P) + rk (lin X ⊓ P) = rk (lin X) + rk P :=
    Submodule.finrank_sup_add_finrank_inf_eq _ _
  rw [← h, inf_comm P B]
  exact Nat.add_le_add_left (mono (inf_le_inf_right _ (cut.meet.le.trans inf_le_left))) _

theorem restore_right (st : Strong S Q) (cut : MaxCut S X Y Q B)
    (sub : Q ≤ R) (cover : ∀ x ∈ Y, x ∈ P ∨ x ∈ R)
    (small : rk P + rk R ≤ rk (whole Y Q) + 2) (proper : rk R < rk (whole Y Q)) :
    R ⊓ B ≠ B := by
  intro full
  let L := Y \ (R : Set K)
  have ls : L ⊆ S := Set.sdiff_subset.trans (by rw [cut.rest]; exact Set.sdiff_subset)
  have left : lin L ≤ P :=
    Submodule.span_le.mpr fun _ h ↦ (cover _ h.1).resolve_right h.2
  have right : whole (S \ L) Q ≤ lin X ⊔ R := by
    refine sup_le (sub.trans le_sup_right) (Submodule.span_le.mpr ?_)
    intro x hx
    by_cases h : x ∈ X
    · exact Submodule.mem_sup_left (Submodule.subset_span h)
    have hy : x ∈ Y := by rw [cut.rest]; exact ⟨hx.1,h⟩
    exact Submodule.mem_sup_right (by_contra fun no ↦ hx.2 ⟨hy,no⟩)
  have bound := join cut R
  rw [full, show rk B = 3 from cut.rank] at bound
  have total := balance cut
  have a := mono left
  have b := mono right
  have gap : whole (S \ L) Q ≠ whole S Q :=
    fun eq ↦ (show rk (whole (S \ L) Q) < rk (whole S Q) by omega).ne (congrArg rk eq)
  have low : 3 ≤ rk (boundary L (S \ L) Q) := st L ls gap
  have h := Deletion.cut Q ls (show S \ L = _ from rfl)
  omega

end Maximal
end GroupOptimization.GeneralDeltaIP.Terminal

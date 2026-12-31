import GeneralDeltaChallenges.TerminalSpokes

/-! # Moving all boundary columns onto the separated side -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Module

theorem closeCut : CloseCut := by
  intro K _ _ _ S X Y Q B cut strong
  let L := X ∪ (S ∩ (B : Set K))
  let R := S \ L
  have sub : L ⊆ S := Set.union_subset cut.sub Set.inter_subset_left
  have rest : R ⊆ Y := by
    rw [cut.rest]
    exact fun _ h ↦ ⟨h.1, fun hx ↦ h.2 (.inl hx)⟩
  have left : lin L = lin X := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono Set.subset_union_left)
    rintro x (hx | hx)
    · exact Submodule.subset_span hx
    exact (show B ≤ lin X from cut.meet.le.trans inf_le_left) hx.2
  have le : whole R Q ≤ whole Y Q := sup_le_sup le_rfl (Submodule.span_mono rest)
  have top : whole Y Q ≤ whole S Q := by
    rw [cut.rest]
    exact sup_le_sup le_rfl (Submodule.span_mono Set.sdiff_subset)
  have proper : whole R Q ≠ whole S Q := fun eq ↦
    cut.right (le_antisymm top (eq.ge.trans le))
  have meet : B = boundary L R Q := by
    symm
    apply Submodule.eq_of_le_of_finrank_le
    · rw [cut.meet]
      exact inf_le_inf left.le le
    rw [cut.rank]
    exact strong L sub proper
  have right : whole R Q = whole Y Q := by
    have inc : B ≤ whole R Q := meet.le.trans inf_le_right
    refine le_antisymm le (sup_le le_sup_left (Submodule.span_le.mpr ?_))
    intro y hy
    rw [cut.rest] at hy
    by_cases h : y ∈ L
    · exact inc ((show y ∈ X ∨ y ∈ S ∩ (B : Set K) from h).resolve_left hy.2).2
    exact Submodule.mem_sup_right (Submodule.subset_span (show y ∈ R from ⟨hy.1, h⟩))
  exact ⟨L, R, ⟨sub, rfl, meet, cut.rank, left ▸ cut.left, proper⟩, left, right,
    fun _ hs hb ↦ .inr ⟨hs,hb⟩⟩

end GroupOptimization.GeneralDeltaIP.Terminal

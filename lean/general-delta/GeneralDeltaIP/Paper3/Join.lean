import GeneralDeltaIP.Paper3.FlagWidth
import GeneralDeltaIP.Profile.Replacement

/-! # Interface data preserved by recombining panels -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Panel Replication Saturation Module Matrix Separation

variable {X Y : Type} {t : ℕ} (P : Panel X t) (Q : Panel Y t)

theorem right_projection : copies (P.join Q) Sum.inr =
    Display.space (fromRows Q.B Q.A) := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨i | i, rfl⟩
    · exact Submodule.zero_mem (Display.space (fromRows Q.B Q.A))
    · exact Submodule.subset_span ⟨i, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact mem_copies.mpr
      ⟨_, Submodule.subset_span (s := Set.range (P.matrix Q).row) ⟨Sum.inr i, rfl⟩, rfl⟩

variable [Fintype X] [Fintype Y]

theorem binary_left : left (modTwo (P.join Q)) = P.side.privateSpace := by
  rw [modTwo_join]
  ext x
  exact Trace.mem_glue_left _ _ x

theorem binary_right : right (modTwo (P.join Q)) = Q.side.privateSpace := by
  rw [modTwo_join]
  ext x
  exact Trace.mem_glue_right _ _ x

theorem binary_order : cutOrder (modTwo (P.join Q)) (Set.range Sum.inl) = t := by
  rw [modTwo_join, Trace.cutOrder_glue, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Each rational private space is included in the corresponding section.
The reduction gives the opposite dimension bound and forces exactness. -/
theorem rational_interface :
    right (P.join Q) = Display.space Q.A ∧ cutOrder (P.join Q) (Set.range Sum.inl) = t := by
  have hr : Display.space Q.A ≤ right (P.join Q) := fun _ hy ↦ P.private_right Q hy
  have hl : Display.space P.A ≤ left (P.join Q) := fun _ hx ↦ P.private_left Q hx
  have hdim := rank_eq (P.join Q)
  have hdim' := Trace.finrank_glue P.side Q.side
  rw [← modTwo_join, P.section_eq, Q.section_eq, finrank_modTwo, finrank_modTwo,
    finrank_modTwo, Nat.card_eq_fintype_card, Fintype.card_fin] at hdim'
  have hle := (cut_bound (P.join Q) (Set.range Sum.inl)).1
  rw [binary_order] at hle
  have hp := Submodule.finrank_mono hl
  have hq := Submodule.finrank_mono hr
  exact ⟨(Submodule.eq_of_le_of_finrank_le hr (by omega)).symm, by omega⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3

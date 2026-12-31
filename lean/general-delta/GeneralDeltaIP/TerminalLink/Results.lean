import GeneralDeltaIP.TerminalLink.Step

/-! # Linking a column interface while spanning modulo the public subspace -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Module

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {A Q : Submodule (ZMod 2) K} {M H S : Set K} {k : ℕ}

namespace Linking

theorem start (order : ∀ X ⊆ S, finrank (ZMod 2) A ≤
    finrank (ZMod 2) ↥(whole X A ⊓ whole (S \ X) Q)) :
    Bound A Q S ∅ (finrank (ZMod 2) A + finrank (ZMod 2) (whole S Q)) := by
  intro U V au qv _ _ cover
  let X := {x ∈ S | x ∈ U}
  have left : whole X A ≤ U :=
    sup_le au (Submodule.span_le.mpr fun _ h ↦ h.2)
  have right : whole (S \ X) Q ≤ V := by
    refine sup_le qv (Submodule.span_le.mpr fun x hx ↦ ?_)
    exact (cover x hx.1).resolve_left fun h ↦ hx.2 ⟨hx.1,h⟩
  have all : whole S Q ≤ U ⊔ V := by
    refine sup_le (qv.trans le_sup_right) (Submodule.span_le.mpr fun x hx ↦ ?_)
    exact (cover x hx).elim Submodule.mem_sup_left Submodule.mem_sup_right
  have first := (order X (fun _ h ↦ h.1)).trans
    (Submodule.finrank_mono (inf_le_inf left right))
  rw [lin, Submodule.span_empty, finrank_bot, add_zero, add_comm,
    ← Submodule.finrank_sup_add_finrank_inf_eq U V]
  exact Nat.add_le_add (Submodule.finrank_mono all) first

theorem Bound.finish (h : Bound A Q M H k)
    (ind : finrank (ZMod 2) Q + finrank (ZMod 2) (lin H) ≤ finrank (ZMod 2) (whole H Q)) :
    ∃ I ⊆ M ∪ H, Bound A Q ∅ I k ∧
      finrank (ZMod 2) Q + finrank (ZMod 2) (lin I) ≤ finrank (ZMod 2) (whole I Q) := by
  induction M, Set.toFinite M using Set.Finite.induction_on generalizing H with
  | empty => exact ⟨H, Set.subset_union_right, h, ind⟩
  | @insert e M _ _ ih =>
    rcases h.step with del | ⟨out, con⟩
    · obtain ⟨I, sub, ok⟩ := ih del ind
      exact ⟨I, sub.trans (Set.union_subset_union_left _ (Set.subset_insert e M)), ok⟩
    have grow : finrank (ZMod 2) (whole H Q) < finrank (ZMod 2) (whole (insert e H) Q) := by
      by_contra! bad
      have le : whole H Q ≤ whole (insert e H) Q :=
        sup_le_sup le_rfl (Submodule.span_mono (Set.subset_insert _ _))
      apply out
      rw [Submodule.eq_of_le_of_finrank_le le bad]
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_insert _ _))
    have r := insert_rank (show e ≠ 0 from fun eq ↦ out (eq.symm ▸ (whole H Q).zero_mem)) H
    obtain ⟨I, sub, ok⟩ := ih con (by omega)
    rw [show M ∪ insert e H = insert e M ∪ H by ext; simp; tauto] at sub
    exact ⟨I, sub, ok⟩

theorem disjoint_of_rank (h : finrank (ZMod 2) Q + finrank (ZMod 2) (lin H) ≤
    finrank (ZMod 2) (whole H Q)) : Disjoint (lin H) Q := by
  have := Submodule.finrank_sup_add_finrank_inf_eq Q (lin H)
  unfold whole at h
  exact Disjoint.symm (disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega)))

end Linking

theorem link : Link := by
  intro K _ _ _ S A Q _ order
  obtain ⟨I, sub, bound, ind⟩ :=
    (Linking.start order).finish (by rw [whole, lin, Submodule.span_empty, finrank_bot,
      add_zero, sup_bot_eq])
  rw [Set.union_empty] at sub
  have last := bound (whole I A) (whole I Q) le_sup_left le_sup_left le_sup_right
    le_sup_right (fun _ h ↦ h.elim)
  have le : whole I Q ≤ whole S Q := sup_le_sup le_rfl (Submodule.span_mono sub)
  have q := Submodule.finrank_mono le
  have a := Submodule.finrank_sup_add_finrank_inf_eq A (lin I)
  change finrank (ZMod 2) (whole I A) + _ = _ at a
  exact ⟨I, sub, Linking.disjoint_of_rank (by omega), Linking.disjoint_of_rank ind,
    Submodule.eq_of_le_of_finrank_le le (by omega)⟩

end GroupOptimization.GeneralDeltaIP.Terminal

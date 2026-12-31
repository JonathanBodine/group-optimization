import GeneralDeltaChallenges.Pair

/-! # Balancing marked labels by whole cells

The selection step of f35400e2dce7f4c1. Stop as soon as a third of
the marks are covered. The final cell adds at most another third.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Pair

variable {ι C : Type} {tag : ι → C} {Q : Set ι} {b : ℕ}

/-- Among a finite collection of cells containing at least a third of
the marks, some subcollection covers between one and two thirds. -/
theorem Marked.select (h : Marked tag Q b) (hb : 3 * b ≤ Q.ncard)
    (S : Set C) (hs : S.Finite) (hn : Q.ncard ≤ 3 * (Q ∩ tag ⁻¹' S).ncard) :
    ∃ T ⊆ S, Q.ncard ≤ 3 * (Q ∩ tag ⁻¹' T).ncard ∧
      3 * (Q ∩ tag ⁻¹' T).ncard ≤ 2 * Q.ncard := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨∅,Set.Subset.rfl,hn,by simp⟩
  | @insert c S _ _ ih =>
    by_cases he : Q.ncard ≤ 3 * (Q ∩ tag ⁻¹' S).ncard
    · obtain ⟨T,ht,lo,hi⟩ := ih he
      exact ⟨T,ht.trans (Set.subset_insert ..),lo,hi⟩
    refine ⟨insert c S,Set.Subset.rfl,hn,?_⟩
    have hc := h c
    rw [Nat.card_coe_set_eq] at hc
    rw [Set.insert_eq,Set.preimage_union,Set.inter_union_distrib_left]
    have := Set.ncard_union_le (Q ∩ tag ⁻¹' {c}) (Q ∩ tag ⁻¹' S)
    omega

theorem balance : Balance := by
  intro ι C _ _ tag Q b h hb
  simp only [Nat.card_coe_set_eq] at hb ⊢
  obtain ⟨T,_,lo,hi⟩ := h.select hb Set.univ Set.finite_univ (by simp; omega)
  refine ⟨T,lo,?_⟩
  have total := Set.ncard_inter_add_ncard_sdiff_eq_ncard Q (tag ⁻¹' T)
  rw [Set.sdiff_eq] at total
  omega

end GroupOptimization.GeneralDeltaIP.Pair

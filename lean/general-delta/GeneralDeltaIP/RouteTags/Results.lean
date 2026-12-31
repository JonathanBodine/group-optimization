import GeneralDeltaIP.RouteTags.Basic

/-! # Distinct offers with freely routable representatives -/

namespace GroupOptimization.GeneralDeltaIP.Routing

open Function Signed
open scoped Classical

open ChooseTags in
theorem chooseTags : ChooseTags := by
  intro V I K J _ _ _ G C Z P offers F a d full free small few size cost high
  have build (S : Set K) (incl : S ⊆ F) :
      ∃ (q : S → J) (r : S → V) (H : Set V),
        Injective q ∧ Injective r ∧ Disjoint (Set.range r) Z ∧
        (∀ u, offers u.val (q u) ∧ r u ∈ P (q u)) ∧ Free G C (Z ∪ Set.range r) ∧
        (∀ u, P (q u) ⊆ H) ∧ H.ncard ≤ 3*S.ncard := by
    induction S, S.toFinite using Set.Finite.induction_on with
    | empty =>
      have empty : Set.range (isEmptyElim : ↥(∅ : Set K) → V) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨u,_⟩
        exact isEmptyElim u
      refine ⟨isEmptyElim,isEmptyElim,∅,injective_of_subsingleton _,injective_of_subsingleton _,
        ?_,fun u ↦ isEmptyElim u,?_,fun u ↦ isEmptyElim u,by simp⟩
      · rw [empty]
        exact disjoint_bot_left
      rw [empty,Set.union_empty]
      exact free
    | @insert k S fresh _ ih =>
      obtain ⟨q,r,H,iq,ir,off,valid,hfree,cover,budget⟩ :=
        ih ((Set.subset_insert _ _).trans incl)
      have count : S.ncard ≤ d := by
        have le := Set.ncard_le_ncard (Set.subset_univ S)
        rw [Set.ncard_univ,Nat.card_eq_fintype_card] at le
        exact le.trans few
      have roots : (Set.range r).ncard = S.ncard := by
        rw [Set.ncard_range_of_injective ir,Nat.card_coe_set_eq]
      have lim := Set.ncard_union_le Z (Set.range r)
      obtain ⟨x,⟨hx,avoid⟩,new,hxFree⟩ :=
        next_vertex full hfree (a := a) (d := d) (H := H) (by omega) (by omega)
          size (high k (incl (Set.mem_insert _ _)))
      obtain ⟨j,offered,hit⟩ := Set.mem_iUnion₂.mp hx
      have unused : j ∉ Set.range q := by
        rintro ⟨u,rfl⟩
        exact avoid (cover u hit)
      refine ⟨add k q j,add k r x,P j ∪ H,inj_add iq unused,
        inj_add ir (fun h ↦ new (.inr h)),?_,?_,?_,?_,?_⟩
      · rw [range_add fresh]
        exact Set.disjoint_insert_left.mpr ⟨fun h ↦ new (.inl h),off⟩
      · intro u
        unfold add
        split
        · next hu => exact valid ⟨u,hu⟩
        · next hu =>
            rw [u.property.resolve_right hu]
            exact ⟨offered,hit⟩
      · rw [range_add fresh,Set.union_insert]
        exact hxFree
      · intro u
        unfold add
        split
        · exact (cover _).trans Set.subset_union_right
        exact Set.subset_union_left
      rw [Set.ncard_insert_of_notMem fresh]
      have value := cost j
      exact (Set.ncard_union_le _ _).trans (by omega)
  obtain ⟨q,r,_,iq,ir,off,valid,good,_⟩ := build F Set.Subset.rfl
  exact ⟨q,r,iq,ir,off,valid,good⟩

end GroupOptimization.GeneralDeltaIP.Routing

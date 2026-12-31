import GeneralDeltaIP.CliqueThroughSlots.Active

/-! # Realizing the through bit on retained contacts -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Function ThroughSlots

theorem throughSlots : ThroughSlots := by
  intro E M _ _ _ k l U A W Q tag f g R O β r w T disp clear dis roots allow i
  change Solution (privateSpace (fold A f O) tag i) (tag ⁻¹' {i}) f g (T i) (r i) (w i) β
  by_cases active : (boundary A tag f i ∩ R).Nontrivial
  · have eq : T i = boundary A tag f i ∩ R := ite_eq_left active
    have hit : (T i).Nonempty := eq.symm ▸ active.nonempty
    have hr := roots i hit
    have allowed := allow i
    rw [eq] at hr allowed ⊢
    by_cases sub : boundary A tag f i ⊆ R
    · rw [Set.inter_eq_self_of_subset_left sub] at allowed ⊢
      exact full disp clear dis sub hr.1 allowed
    have lt := Set.ncard_lt_ncard (show boundary A tag f i ∩ R ⊂ boundary A tag f i from
      ⟨Set.inter_subset_left,fun h ↦ sub (fun _ hx ↦ (h hx).2)⟩)
    have small := disp.boundary_small i
    obtain ⟨v,hv,ne⟩ := active.exists_ne (r i)
    have pair : ({r i,v} : Set M) ⊆ boundary A tag f i ∩ R :=
      Set.insert_subset hr (Set.singleton_subset_iff.mpr hv)
    have same := Set.eq_of_subset_of_ncard_le pair (by rw [Set.ncard_pair ne.symm]; omega)
    exact two disp clear dis hr hv ne.symm same.symm.subset allowed
  have eq : T i = ∅ := ite_eq_right active
  rw [eq]
  refine ⟨0,∅,fun _ ↦ i,⟨Set.empty_subset _,fun ⟨_,h⟩ ↦ h.elim,?_,
    fun _ hv ↦ hv.elim⟩,fun _ hv ↦ hv.elim⟩
  intro x _ sub
  exact funext fun j ↦ by_contra fun ne ↦ sub (show j ∈ support x from ne)

end GroupOptimization.GeneralDeltaIP.Clique

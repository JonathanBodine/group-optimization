import GeneralDeltaIP.TerminalSpokes.Basic

/-! # The four labels account for all outside points -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Module Relations
open scoped Classical

theorem fourSpokes : FourSpokes := by
  intro K _ _ _ M _ X B t h rank incl dim
  have out : ¬ X ⊆ (B : Set K) := by
    intro sub
    have bound := Submodule.finrank_mono (show lin X ≤ B from Submodule.span_le.mpr sub)
    omega
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp out
  let a : outside X B := ⟨x,hx,nx⟩
  have span := Spokes.span_eq h.strong rank a
  obtain ⟨f,inj,read⟩ := Spokes.label h a (by rw [whole,sup_eq_right.mpr incl,dim,rank])
  have count : (outside X B).ncard = Fintype.card ↥(outside X B) := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  have card : (outside X B).ncard = 4 := by
    apply le_antisymm
    · rw [count,← h.card]
      exact Fintype.card_le_of_injective f inj
    rw [← dim,← span]
    exact finrank_span_le_ncard _ (Set.toFinite _)
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [← count,card,h.card]⟩).2
  refine ⟨card,span,?_⟩
  intro z hz simple
  obtain ⟨i,j,eq⟩ : ∃ i j, t z = pair i j := by
    rcases simple with zero|pair
    · exact ⟨f a,f a,zero.trans (self_pair _).symm⟩
    exact pair
  obtain ⟨u,rfl⟩ := onto i
  obtain ⟨v,rfl⟩ := onto j
  exact ⟨u.val,u.property,v.val,v.property,h.pub.inj hz (read u v).1
    (eq.trans (read u v).2.symm)⟩

end GroupOptimization.GeneralDeltaIP.Terminal

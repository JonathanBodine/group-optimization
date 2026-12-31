import GeneralDeltaIP.WingExposure.Detached

/-! # Exposing the directions of a large order-two wing

An unexposed chart would have at most two live labels but at least
three nonslots. The resulting nonempty detached remainder contradicts
three-connectivity (0cd950cacba72db5).
-/

namespace GroupOptimization.GeneralDeltaIP.Wing

open Binary Exposure
open scoped Classical

theorem exposure : Exposure := by
  intro ι _ U D hc active size
  have hd := active.2.1
  by_contra none
  have hn : Unexposed U D := fun P shown ↦ none ⟨P.slots,P.inside,P.basis,shown⟩
  obtain ⟨P⟩ := chart_exists U D
  have kept : (remainder P).Nonempty := by
    by_contra empty
    have sub : D \ P.slots ⊆ {i | i ∈ D ∧ P.Live i} := by
      intro i hi
      exact ⟨hi.1,by_contra fun dead ↦ empty ⟨i,hi.1,dead,fun slot ↦ (hi.2 slot).elim⟩⟩
    have few := live_count singleton hc hd hn P
    have many := residual_three hc size P
    have le := Nat.card_le_card_of_injective (Set.inclusion sub) (Set.inclusion_injective _)
    omega
  have outside : (remainder P)ᶜ.Nonempty := by
    have large := cutOrder_le_card U Dᶜ
    rw [cutOrder_compl,hd,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at large
    obtain ⟨i,hi⟩ := (Set.ncard_pos Dᶜ.toFinite).mp (by omega)
    exact ⟨i,fun h ↦ hi h.1⟩
  exact no_detached hc kept outside (detached hc hd hn P)

end GroupOptimization.GeneralDeltaIP.Wing

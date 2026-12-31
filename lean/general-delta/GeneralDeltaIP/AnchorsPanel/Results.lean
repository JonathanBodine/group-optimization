import GeneralDeltaChallenges.AnchorsPanel
import GeneralDeltaIP.SignalEndRules.Results

/-! # The size and equations of the endpoint test panel -/

namespace GroupOptimization.GeneralDeltaIP.Anchors

open Relations Signal

theorem panelSize : PanelSize := by
  classical
  intro n C _ r c p D
  simp only [testPanel]
  refine (Set.ncard_union_le _ _).trans (Nat.add_le_add Set.ncard_image_le ?_)
  rw [← Set.image_univ]
  apply le_trans Set.ncard_image_le
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_bool, mul_comm]

theorem panelEquations : PanelEquations := by
  classical
  intro n S T C _ P r c p D x z
  obtain ⟨_,through,zero,_⟩ := endRules P
  have pair (u) : ends P x z (p u,false) = ends P x z (p u,true) ↔ x (p u) = 0 := by
    rw [← through x z (p u)]
    exact (by decide : ∀ a b : ZMod 2, a = b ↔ a + b = 0) _ _
  constructor
  · rintro ⟨bulk,ties⟩
    refine ⟨fun u ↦ (pair u).mp (ties _ _ (.inr ⟨u,rfl,rfl⟩)), ?_⟩
    have common (s : C) : ∃ value, ∀ i ∈ D, c i = s → ends P x z (r i) = value := by
      by_cases used : ∃ j ∈ D, c j = s
      · obtain ⟨j,hj,eq⟩ := used
        exact ⟨ends P x z (r j),fun i hi e ↦ ties _ _
          (.inl ⟨i,hi,j,hj,e.trans eq.symm,rfl,rfl⟩)⟩
      exact ⟨0,fun i hi e ↦ (used ⟨i,hi,e⟩).elim⟩
    choose v hv using common
    refine ⟨v, ?_⟩
    funext i
    by_cases hi : i ∈ D
    · exact (hv _ i hi rfl).trans (ite_eq_left hi).symm
    have eq := bulk (r i) (.inr ⟨i,hi,rfl⟩) (0,false) (.inl rfl)
    exact (eq.trans (zero x z)).trans (ite_eq_right hi).symm
  · rintro ⟨pins,v,eq⟩
    have read (i) : ends P x z (r i) = if i ∈ D then v (c i) else 0 := congrFun eq i
    have van : ∀ i ∈ (testPanel r c p D).bulk, ends P x z i = 0 := by
      rintro i (rfl | ⟨a,ha,rfl⟩)
      · exact zero x z
      · exact (read a).trans (ite_eq_right ha)
    refine ⟨fun i hi j hj ↦ (van i hi).trans (van j hj).symm, ?_⟩
    rintro i j (⟨a,ha,b,hb,same,rfl,rfl⟩ | ⟨u,rfl,rfl⟩)
    · rw [read,read,ite_eq_left ha,ite_eq_left hb,same]
    exact (pair u).mpr (pins u)

end GroupOptimization.GeneralDeltaIP.Anchors

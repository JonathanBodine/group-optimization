import GeneralDeltaIP.One.Compare
import GeneralDeltaIP.Components.Relabel
import GeneralDeltaIP.Saturation.Projection

/-! # Rank agreement and the case of a binary zero cut -/

namespace GroupOptimization.GeneralDeltaIP.One

open Binary Replication Saturation Cap Module

variable {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)) (X : Set ι)

/-- The dimensions of both binary spaces lie in the closed interval
between the two rational dimensions. -/
theorem order_le : cutOrder (modTwo L) X ≤ cutOrder L X := by
  have := cutOrder_add_finrank_sectionSpace L X
  have := cutOrder_add_finrank_sectionSpace (modTwo L) X
  have := finrank_sectionSpace_modTwo_ge L X
  have := finrank_project_modTwo_le L X
  omega

theorem exact_of_order_eq (he : cutOrder (modTwo L) X = cutOrder L X) :
    sectionSpace (modTwo L) X = modTwo (sectionSpace L X) ∧
    project (modTwo L) X = modTwo (project L X) := by
  classical
  have := cutOrder_add_finrank_sectionSpace L X
  have := cutOrder_add_finrank_sectionSpace (modTwo L) X
  have := finrank_sectionSpace_modTwo_ge L X
  have := finrank_project_modTwo_le L X
  refine ⟨(Submodule.eq_of_le_of_finrank_eq (modTwo_sectionSpace_le L X) ?_).symm,
    (project_modTwo_eq_iff L X).mpr (by omega)⟩
  rw [finrank_modTwo]
  omega

/-- Even if the cut order drops, an interval of length one has no
intermediate integer dimension. Either operation suffices at equality. -/
theorem endpoints (ht : cutOrder L X ≤ 1) :
    project (modTwo L) X = modTwo (project L X) ∨
    project (modTwo L) X = modTwo (sectionSpace L X) := by
  classical
  have := cutOrder_add_finrank_sectionSpace L X
  have := finrank_project_modTwo_le L X
  have h := (modTwo_sectionSpace_le L X).trans (sectionSpace_le_project _ _)
  rw [project_modTwo_eq_iff]
  by_cases he : finrank (ZMod 2) (project (modTwo L) X) = finrank ℚ (project L X)
  · exact .inl he
  refine .inr (Submodule.eq_of_le_of_finrank_le h ?_).symm
  rw [finrank_modTwo]
  omega

theorem zero [Fintype X] (hp : AtMost (project L X) 1)
    (hs : AtMost (sectionSpace L X) 1) (ht : cutOrder L X ≤ 1)
    (hz : cutOrder (modTwo L) X = 0) :
    ∃ (κ : Type) (_ : Fintype κ) (M : Submodule ℚ (κ → ℚ)), Minor L M ∧
      Nat.card κ ≤ Nat.card ↥(Xᶜ : Set ι) + cutOrder L X ∧
      Expansion (modTwo M) (modTwo L) ∧ d₂ L ≤ d₂ M := by
  classical
  have hr : Regular (project (modTwo L) X) := by
    rcases endpoints L X ht with h | h
    · rw [h]
      exact regular_modTwo_of_atMost_one hp
    · rw [h]
      exact regular_modTwo_of_atMost_one hs
  have hY : ∃ M : Submodule ℚ (↥(Xᶜ : Set ι) → ℚ), Minor L M ∧
      project (modTwo L) Xᶜ = modTwo M := by
    rcases endpoints L Xᶜ (by rwa [cutOrder_compl]) with h | h
    · exact ⟨_,.project .refl _,h⟩
    · exact ⟨_,.sectionSpace .refl _,h⟩
  obtain ⟨M,hm,hM⟩ := hY
  let e := Equiv.Set.sumCompl X
  have he : copies (directSum (project (modTwo L) X) (modTwo M)) e.symm = modTwo L := by
    rw [← hM,← split_of_order_zero X hz]
    exact copies_leftInverse _ e.apply_symm_apply
  refine ⟨_,inferInstance,M,hm,Nat.le_add_right _ _,?_,?_⟩
  · rw [← he]
    exact (Expansion.refl.independent hr).read _
  · rw [d₂,← he]
    exact (regularDistance_copies_le _ _).trans (hr.independent_le _)

end GroupOptimization.GeneralDeltaIP.One

import GeneralDeltaIP.Separation.Sections
import GeneralDeltaIP.Binary.CutOrder

/-! # Two private dimensions and one common cut order -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Separation

open Binary Replication Module

variable {K X Y ι : Type} [Field K]

theorem rank_sections [Fintype ι] (U : Submodule K (ι → K)) (S : Set ι) :
    finrank K U = finrank K (sectionSpace U S) + finrank K (sectionSpace U Sᶜ) +
      cutOrder U S := by
  have h := cutOrder_add_finrank_sectionSpace U Sᶜ
  rw [cutOrder_compl] at h
  have := finrank_sectionSpace_add_finrank_project U S
  omega

theorem rank_eq [Fintype X] [Fintype Y] (L : Submodule K (X ⊕ Y → K)) :
    finrank K L = finrank K (left L) + finrank K (right L) +
      cutOrder L (Set.range Sum.inl) := by
  have hc : (Set.range (Sum.inl : X → X ⊕ Y))ᶜ = Set.range Sum.inr := by
    ext i
    cases i <;> simp
  have hr := rank_sections L (Set.range Sum.inl)
  rw [hc] at hr
  have h {α β : Type} (U : Submodule K (β → K)) (f : α → β) :
      finrank K (copies (sectionSpace U (Set.range f)) (Set.rangeFactorization f)) =
        finrank K (sectionSpace U (Set.range f)) :=
    (Submodule.equivMapOfInjective _
      (read_injective (π := Set.rangeFactorization f) Set.rangeFactorization_surjective) _).finrank_eq.symm
  rw [left_range, right_range, h, h]
  exact hr

end GroupOptimization.GeneralDeltaIP.Separation

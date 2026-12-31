import GeneralDeltaChallenges.RegularMarks
import GeneralDeltaIP.RegularPredict.Results

/-! # Row samples controlling the rank of an intersection cut -/

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module
open scoped Classical

variable {n : ℕ} {B : Mat n} {S T A C Y H : Finset (Fin n)}

theorem rect_mono (B : Mat n) (hs : S ⊆ A) (ht : T ⊆ C) :
    (rect B S T).rank ≤ (rect B A C).rank :=
  rank_submatrix_le (rect B A C) (fun i : ↥S ↦ ⟨i.val,hs i.property⟩)
    (fun j : ↥T ↦ ⟨j.val,ht j.property⟩)

theorem rect_rows_le (B : Mat n) (C : Finset (Fin n)) (inc : A ⊆ S ∪ T) :
    (rect B A C).rank ≤ (rect B S C).rank + (rect B T C).rank := by
  let U := Submodule.span (ZMod 2) (Set.range (rect B S C).row)
  let V := Submodule.span (ZMod 2) (Set.range (rect B T C).row)
  have sub : Submodule.span (ZMod 2) (Set.range (rect B A C).row) ≤ U ⊔ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rcases mem_union.mp (inc i.property) with hs|ht
    · exact (le_sup_left : U ≤ U ⊔ V) (Submodule.subset_span ⟨⟨i.val,hs⟩,rfl⟩)
    exact (le_sup_right : V ≤ U ⊔ V) (Submodule.subset_span ⟨⟨i.val,ht⟩,rfl⟩)
  simp only [rank_eq_finrank_span_row]
  exact (Submodule.finrank_mono sub).trans
    ((Nat.le_add_right _ _).trans_eq (Submodule.finrank_sup_add_finrank_inf_eq U V))

theorem rect_transpose (B : Mat n) (S T : Finset (Fin n)) :
    (rect Bᵀ T S).rank = (rect B S T).rank :=
  rank_transpose (rect B S T)

theorem rect_cols_le (B : Mat n) (C : Finset (Fin n)) (inc : A ⊆ S ∪ T) :
    (rect B C A).rank ≤ (rect B C S).rank + (rect B C T).rank := by
  simpa only [rect_transpose] using rect_rows_le Bᵀ C inc

theorem mark : Mark := by
  intro n k B Y small enough
  obtain ⟨J,num,full⟩ := spanningRows (rect B Y Yᶜ)
  let A := J.toFinset.image Subtype.val
  have sub : A ⊆ Y := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact j.property
  have size : A.card ≤ k := by
    unfold A
    rw [card_image_of_injective _ Subtype.val_injective,
      Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,num]
    exact small
  have count := card_sdiff_add_card_eq_card sub
  obtain ⟨D,inc,eq⟩ := exists_subset_card_eq (show k - A.card ≤ (Y \ A).card by omega)
  have dis : Disjoint A D := disjoint_left.mpr fun i hi hd ↦ (mem_sdiff.mp (inc hd)).2 hi
  have inside : A ∪ D ⊆ Y := union_subset sub (inc.trans sdiff_subset)
  refine ⟨A ∪ D,⟨inside,(rect_mono B inside (Subset.refl _)).antisymm ?_⟩,?_⟩
  · rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row,← full]
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    rintro _ ⟨j,hj,rfl⟩
    have ha : j.val ∈ A := mem_image_of_mem _ (Set.mem_toFinset.mpr hj)
    exact ⟨⟨j.val,mem_union_left _ ha⟩,rfl⟩
  rw [card_union_of_disjoint dis,eq]
  omega

theorem spanned.rank_eq (h : spanned B Y H) (sub : T ⊆ Yᶜ) :
    (rect B Y T).rank = (rect B H T).rank := by
  have equal : Submodule.span (ZMod 2) (Set.range (rect B H Yᶜ).row) =
      Submodule.span (ZMod 2) (Set.range (rect B Y Yᶜ).row) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨⟨i.val,h.1 i.property⟩,rfl⟩
    simpa only [rank_eq_finrank_span_row] using h.2
  refine le_antisymm ?_ (rect_mono B h.1 (Subset.refl _))
  rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have mem : (rect B Y Yᶜ).row i ∈ Submodule.span (ZMod 2) (Set.range (rect B H Yᶜ).row) := by
    rw [equal]
    exact Submodule.subset_span ⟨i,rfl⟩
  change (rect B Y T).row i ∈ Submodule.span (ZMod 2) (Set.range (rect B H T).row)
  rw [Submodule.mem_span_range_iff_exists_fun] at mem ⊢
  obtain ⟨f,hf⟩ := mem
  refine ⟨f,?_⟩
  funext j
  simpa only [Finset.sum_apply,Pi.smul_apply,rect,row_apply,submatrix_apply] using
    congrFun hf ⟨j.val,sub j.property⟩

theorem markBound : MarkBound := by
  intro n B Y H P sym span
  have cols : (Y ∩ P)ᶜ ⊆ Pᶜ ∪ (P ∩ Yᶜ) := by
    intro i hi
    simp at hi ⊢
    tauto
  have rows : H ⊆ (H ∩ P) ∪ Pᶜ := by
    intro i hi
    simpa [hi] using em (i ∈ P)
  have flip : (rect B Pᶜ P).rank = (rect B P Pᶜ).rank := by
    simpa only [sym] using rect_transpose B P Pᶜ
  have small : (rect B (H ∩ P) (P ∩ Yᶜ)).rank ≤ (H ∩ P).card :=
    (rank_le_card_height _).trans (Fintype.card_coe _).le
  refine (rect_cols_le B (Y ∩ P) cols).trans ?_
  have left := rect_mono B (inter_subset_right (s₁ := Y) (s₂ := P)) (Subset.refl Pᶜ)
  have right := rect_mono B (inter_subset_left (s₁ := Y) (s₂ := P)) (Subset.refl (P ∩ Yᶜ))
  rw [span.rank_eq inter_subset_right] at right
  have extra := rect_rows_le B (P ∩ Yᶜ) rows
  have other := rect_mono B (Subset.refl Pᶜ) (show P ∩ Yᶜ ⊆ P from inter_subset_left)
  omega

theorem crossBound : CrossBound := by
  intro n B Y P
  have sub : (Y ∩ P)ᶜ ⊆ Yᶜ ∪ Pᶜ := by
    intro i hi
    simp at hi ⊢
    tauto
  exact (rect_cols_le B (Y ∩ P) sub).trans
    (Nat.add_le_add (rect_mono B inter_subset_left (Subset.refl _))
      (rect_mono B inter_subset_right (Subset.refl _)))

end GroupOptimization.GeneralDeltaIP.RecoverRegular

import GeneralDeltaIP.GridMany.Outside

/-! # Restricting a deficient terminal cut to a shore

Fill the remaining terminal slots with labels inside the shore. The
outside representatives pay for the part of the order lost by restricting
the cut. A deficient cut must meet the shore on both sides.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid.Many

open Binary
open scoped Classical

variable {E K : Type} [Field K] [Fintype E] {U : Submodule K (E → K)}
    {X Z Y P : Set E} {m : ℕ}

private theorem child (zx : Z ⊆ Xᶜ) (size : Z.ncard = cutOrder U X) (fit : Fits U Xᶜ Z)
    (yx : Y ⊆ X) (count : (Z ∪ Y).ncard = m)
    (left : cutOrder U P < ((Z ∪ Y) ∩ P).ncard)
    (right : cutOrder U P < ((Z ∪ Y) \ P).ncard) :
    (X ∩ P).Nonempty ∧ cutOrder U (X ∩ P) ≤ m := by
  constructor
  · by_contra empty
    have sub : P ⊆ Xᶜ := fun x hx hit ↦ empty ⟨x,hit,hx⟩
    have small : (Z ∪ Y) ∩ P ⊆ Z ∩ P := by
      rintro x ⟨hz|hy,hp⟩
      · exact ⟨hz,hp⟩
      exact (sub hp (yx hy)).elim
    exact left.not_ge ((Set.ncard_le_ncard small).trans (fit P sub))
  have rem : Z \ P ⊆ Z ∩ (X ∪ P)ᶜ := by
    rintro x ⟨hz,hp⟩
    exact ⟨hz,fun h ↦ h.elim (zx hz) hp⟩
  have low := (Set.ncard_le_ncard rem).trans (fit _ (Set.compl_subset_compl.mpr Set.subset_union_left))
  rw [cutOrder_compl] at low
  have high : (Z ∩ P).ncard ≤ ((Z ∪ Y) ∩ P).ncard :=
    Set.ncard_le_ncard (fun _ h ↦ ⟨.inl h.1,h.2⟩)
  have zsum := Set.ncard_inter_add_ncard_sdiff_eq_ncard Z P
  have tsum := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Z ∪ Y) P
  have submod := cutOrder_submodular U X P
  omega

theorem split (no : ∀ T : Set E, Nat.card T = m → ¬ FullyLinked U T)
    (large : m < X.ncard) (small : cutOrder U X ≤ m) :
    ∃ P : Set E, (X ∩ P).Nonempty ∧ (X ∩ Pᶜ).Nonempty ∧
      cutOrder U (X ∩ P) ≤ m ∧ cutOrder U (X ∩ Pᶜ) ≤ m := by
  obtain ⟨Z,zx,size,fit⟩ := representatives U Xᶜ
  rw [cutOrder_compl] at size
  obtain ⟨Y,yx,card⟩ := Set.exists_subset_card_eq
    (show m - Z.ncard ≤ X.ncard by omega)
  have dis : Disjoint Z Y := Set.disjoint_left.mpr fun _ hz hy ↦ zx hz (yx hy)
  have count : (Z ∪ Y).ncard = m := by rw [Set.ncard_union_eq dis,card]; omega
  have bad := no (Z ∪ Y) (by rw [Nat.card_coe_set_eq,count])
  unfold FullyLinked at bad
  push Not at bad
  obtain ⟨P,lt⟩ := bad
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,lt_min_iff] at lt
  obtain ⟨l,lc⟩ := child zx size fit yx count lt.1 lt.2
  have other : (Z ∪ Y) \ Pᶜ = (Z ∪ Y) ∩ P := by
    ext x
    simp
  obtain ⟨r,rc⟩ := child (P := Pᶜ) zx size fit yx count
    (by rw [cutOrder_compl]; exact lt.2) (by rw [cutOrder_compl,other]; exact lt.1)
  exact ⟨P,l,r,lc,rc⟩

end GroupOptimization.GeneralDeltaIP.Grid.Many

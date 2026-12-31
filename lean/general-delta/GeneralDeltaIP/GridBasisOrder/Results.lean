import GeneralDeltaIP.GridBasisOrder.Common

/-! # Spanning both shores of a tight prefix by the corresponding basis labels -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {X Y S R : Set E}
    {P : Set (Set E)} {t : ℕ} {f : E → ℕ}

/-- The two independent sets on a tight cut have total size equal to the
sum of the two ranks. Thus both lower bounds are attained. -/
theorem BasisOrder.rank_split (b : BasisOrder U X Y P t f) (tight : Tight U X Y t S) :
    let R := ordinary X Y P
    rk U (X ∪ (R ∩ S)) = rk U S ∧ rk U (Y ∪ (R \ S)) = rk U Sᶜ := by
  let R := ordinary X Y P
  have left : Disjoint X R := Set.disjoint_left.mpr fun _ x r ↦ r (.inl (.inl x))
  have right : Disjoint Y R := Set.disjoint_left.mpr fun _ y r ↦ r (.inl (.inr y))
  have first : rk U (X ∪ R) = (X ∪ R).ncard := b.first.1
  have total : rk U (X ∪ R) = rk U Set.univ := b.first.2
  have last : rk U (Y ∪ R) = (Y ∪ R).ncard := b.last.1
  have l := Capacity.sub_ind first (Set.union_subset_union_right X
    (show R ∩ S ⊆ R from Set.inter_subset_left))
  have r := Capacity.sub_ind last (Set.union_subset_union_right Y
    (show R \ S ⊆ R from Set.sdiff_subset))
  have lsub : X ∪ (R ∩ S) ⊆ S := Set.union_subset tight.1 Set.inter_subset_right
  have rsub : Y ∪ (R \ S) ⊆ Sᶜ :=
    Set.union_subset (fun _ y ↦ Set.disjoint_left.mp tight.2.1.symm y) (fun _ h ↦ h.2)
  have cut : cutOrder U S + rk U Set.univ = rk U S + rk U Sᶜ := by
    rw [rank_univ]
    exact cutOrder_add_finrank U _
  rw [tight.2.2] at cut
  rw [Set.ncard_union_eq left,b.left] at first
  rw [Set.ncard_union_eq (left.mono_right Set.inter_subset_left),b.left] at l
  rw [Set.ncard_union_eq (right.mono_right Set.sdiff_subset),b.right] at r
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard R S
  have := Linking.mono U lsub
  have := Linking.mono U rsub
  change rk U (X ∪ (R ∩ S)) = rk U S ∧ rk U (Y ∪ (R \ S)) = rk U Sᶜ
  omega

theorem spanPrefix : SpanPrefix := by
  intro E _ U X Y P t f b i
  have tight := b.tight i
  obtain ⟨left,right⟩ := b.rank_split tight
  have span {A B : Set E} (eq : rk U A = rk U B) (inc : A ⊆ B) : B ⊆ hull U A := by
    intro e he
    exact le_antisymm ((Linking.mono U (Set.insert_subset he inc)).trans_eq eq.symm)
      (Linking.mono U (Set.subset_insert _ _))
  exact ⟨span left (Set.union_subset tight.1 Set.inter_subset_right),
    span right (Set.union_subset (fun _ y ↦ Set.disjoint_left.mp tight.2.1.symm y)
      (fun _ h ↦ h.2))⟩

end GroupOptimization.GeneralDeltaIP.Grid

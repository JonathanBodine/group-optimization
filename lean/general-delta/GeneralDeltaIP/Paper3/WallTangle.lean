import GeneralDeltaIP.BlockWidthRestrict.Results
import GeneralDeltaIP.BrickHeight.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.WallWidth

open Binary Relations Device Function Replication BlockWidth
open scoped Classical

variable {E M C : Type} {U Y : Space E} {V : Space M}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M}


/-!
Transport a tangle through whole blocks. Physical fibers may have
arbitrarily many labels. It suffices that each is tangle-small.
-/

variable {A B : Set M}
theorem mono {V : Space M} (sub : A ⊆ B) :
    Forces s V A ⊆ Forces s V B := by
  rintro c ⟨x,hx,sub',hit⟩
  exact ⟨x,hx,sub'.trans sub,hit⟩

theorem leafSet [Fintype M] (s : M → C) (V : Space M) (h : Nat.card A ≤ 1) :
    (Forces s V A).Subsingleton := by
  rw [Nat.card_coe_set_eq,Set.ncard_le_one_iff_subsingleton] at h
  rintro _ ⟨x,_,sx,i,hi,rfl⟩ _ ⟨y,_,sy,j,hj,rfl⟩
  exact congrArg s (h (sx hi) (sy hj))


variable [Fintype E] [Fintype C] {k w : ℕ} {Q : Set E → Prop}
    (tg : Flag.Tangle U k Q) (tiny : ∀ i, Q (t ⁻¹' {i}))

include tg tiny

theorem pieces (X : Set C) (cuts : ∀ Y ⊆ X, cutOrder U (t ⁻¹' Y) ≤ k) :
    Q (t ⁻¹' X) := by
  induction X, Set.toFinite X using Set.Finite.induction_on with
  | empty => simpa using tg.empty
  | @insert c X fresh _ ih =>
    have sub := Set.subset_insert c X
    have right := ih (fun Y h ↦ cuts Y (h.trans sub))
    have top := cuts _ Set.Subset.rfl
    rw [← Set.singleton_union,Set.preimage_union] at top ⊢
    exact tg.union (cuts _ (Set.singleton_subset_iff.mpr (Set.mem_insert c X)))
      (cuts X sub) (tiny c) right top

variable [Fintype M] (follow : Follows t s U V) (con : Consistent s V) (room : 3*w ≤ k)

include follow con room

theorem inside (tree : Layout V w A) : Q (t ⁻¹' Forces s V A) := by
  have charge (B : Set M) (cut : cutOrder V B ≤ w) :
      cutOrder U (t ⁻¹' Forces s V B) ≤ w :=
    (follow _).trans ((BlockWidth.round s V con B).trans cut)
  induction tree with
  | @leaf A one cut =>
    rcases (Forces s V A).eq_empty_or_nonempty with eq|⟨i,hi⟩
    · simpa [eq] using tg.empty
    have eq : Forces s V A = {i} := (leafSet s V one).eq_singleton_of_mem hi
    rw [eq]
    exact tiny i
  | @fork A B dis left right cut ih it =>
    let L := Forces s V A
    let R := Forces s V B
    let P := Forces s V (A ∪ B)
    have sub : L ∪ R ⊆ P :=
      Set.union_subset (mono Set.subset_union_left) (mono Set.subset_union_right)
    have cost : cutOrder U (t ⁻¹' L ∪ t ⁻¹' R) ≤ k := by
      refine (cutOrder_union_le U _ _).trans ((Nat.add_le_add (charge _ left.cut_le)
        (charge _ right.cut_le)).trans ?_)
      omega
    have mid := tg.union ((charge _ left.cut_le).trans (by omega))
      ((charge _ right.cut_le).trans (by omega)) ih it cost
    have low : ∀ Y ⊆ P \ (L ∪ R), cutOrder U (t ⁻¹' Y) ≤ k := by
      intro Y subY
      have dl : Disjoint Y (Forces s V A) :=
        Set.disjoint_left.mpr fun _ hy ha ↦ (subY hy).2 (Or.inl ha)
      have dr : Disjoint Y (Forces s V B) :=
        Set.disjoint_left.mpr fun _ hy hb ↦ (subY hy).2 (Or.inr hb)
      refine (follow Y).trans ((cutOrder_le_finrank_project V _).trans
        ((extra s V con A B Y (subY.trans Set.sdiff_subset) dl dr).trans ?_))
      have := left.cut_le
      have := right.cut_le
      omega
    have eq : (t ⁻¹' L ∪ t ⁻¹' R) ∪ t ⁻¹' (P \ (L ∪ R)) = t ⁻¹' P := by
      rw [← Set.preimage_union,← Set.preimage_union,Set.union_sdiff_cancel sub]
    have rem := pieces tg tiny _ low
    change Q (t ⁻¹' P)
    rw [← eq]
    refine tg.union cost (low _ Set.Subset.rfl) mid rem ?_
    rw [eq]
    exact (charge _ cut).trans (by omega)

theorem wide : w < branchWidth V := by
  by_contra! low
  let X := Forces s V Set.univ
  have left := inside tg tiny follow con room ((branchWidth_le_iff V w).mp low)
  have cuts (Y : Set C) (sub : Y ⊆ Xᶜ) : cutOrder U (t ⁻¹' Y) ≤ k := by
    have dis : Disjoint Y X := disjoint_compl_left.mono_left sub
    have bound := passive s V Set.univ Y dis
    rw [Set.univ_inter,cutOrder_univ] at bound
    exact (follow Y).trans ((cutOrder_le_finrank_project V _).trans
      (bound.trans (Nat.zero_le _)))
  have right := pieces tg tiny _ cuts
  have off := cuts _ Set.Subset.rfl
  have paid : cutOrder U (t ⁻¹' X) ≤ k := by rwa [Set.preimage_compl,cutOrder_compl] at off
  have top : (t ⁻¹' X ∪ t ⁻¹' Xᶜ) = Set.univ := by rw [Set.preimage_compl,Set.union_compl_self]
  have all := tg.union paid off left right (by rw [top,cutOrder_univ]; exact Nat.zero_le _)
  exact tg.not_univ (top ▸ all)

end GroupOptimization.GeneralDeltaIP.Paper.S3.WallWidth

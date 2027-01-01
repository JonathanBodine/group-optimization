import GeneralDeltaChallenges.AstraDiskClasses
import GeneralDeltaIP.BlockWidthLift.Results

/-! # Rounding a layout while keeping entire classes as leaves -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Relations
open scoped Classical

variable {M C : Type} {U : Space M} {s : M → C} {A B : Set M} {X Y : Set C} {k : ℕ}


open BlockWidth

private def Forest (U : Space M) (s : M → C) (k : ℕ) (X : Set C) :=
  X = ∅ ∨ ClassTree U s k X

private lemma mergeClasses (d : Disjoint X Y) (l : Forest U s k X) (r : Forest U s k Y)
    (h : cutOrder U (s ⁻¹' (X ∪ Y)) ≤ k) : Forest U s k (X ∪ Y) := by
  rcases l with rfl | l
  · rwa [Set.empty_union]
  rcases r with rfl | r
  · rw [Set.union_empty]
    exact Or.inr l
  exact Or.inr (.fork d l r h)

private lemma assemble [Fintype C] (cuts : ∀ Y ⊆ X, cutOrder U (s ⁻¹' Y) ≤ k) :
    Forest U s k X := by
  induction X, Set.toFinite X using Set.Finite.induction_on with
  | empty => exact Or.inl rfl
  | @insert c X fresh _ ih =>
    have left : ClassTree U s k {c} := .leaf _ (cuts _ (by simp))
    have right := ih (fun _ h ↦ cuts _ (h.trans (Set.subset_insert _ _)))
    rw [← Set.singleton_union] at cuts ⊢
    exact mergeClasses (by simp [fresh]) (Or.inr left) right (cuts _ Set.Subset.rfl)

private lemma forceMono (h : A ⊆ B) : Forces s U A ⊆ Forces s U B := by
  rintro i ⟨x,hx,h',hit⟩
  exact ⟨x,hx,h'.trans h,hit⟩

private lemma roundClasses [Fintype M] [Fintype C]
    (con : Consistent s U) (tree : Layout U k A) : Forest U s (3*k) (Forces s U A) := by
  have cut (B : Set M) (h : cutOrder U B ≤ k) :=
    (BlockWidth.round s U con B).trans h
  induction tree with
  | @leaf A one h =>
    rcases (Forces s U A).eq_empty_or_nonempty with he|⟨i,hi⟩
    · exact Or.inl he
    have hs : (Forces s U A).Subsingleton := by
      rw [Nat.card_coe_set_eq,Set.ncard_le_one_iff_subsingleton] at one
      rintro _ ⟨x,_,sx,i,hi,rfl⟩ _ ⟨y,_,sy,j,hj,rfl⟩
      exact congrArg s (one (sx hi) (sy hj))
    have low := cut _ h
    rw [hs.eq_singleton_of_mem hi] at low ⊢
    exact Or.inr (.leaf _ (by omega))
  | @fork A B dis left right h ih it =>
    let L := Forces s U A
    let R := Forces s U B
    let P := Forces s U (A ∪ B)
    have sub : L ∪ R ⊆ P :=
      Set.union_subset (forceMono Set.subset_union_left) (forceMono Set.subset_union_right)
    have cost : cutOrder U (s ⁻¹' (L ∪ R)) ≤ 3*k := by
      rw [Set.preimage_union]
      exact (cutOrder_union_le U _ _).trans ((Nat.add_le_add (cut _ left.cut_le)
        (cut _ right.cut_le)).trans (by omega))
    have mid := mergeClasses (con A B dis) ih it cost
    have rem : Forest U s (3*k) (P \ (L ∪ R)) := by
      apply assemble
      intro Y subY
      have dl : Disjoint Y (Forces s U A) :=
        Set.disjoint_left.mpr fun _ hy ha ↦ (subY hy).2 (Or.inl ha)
      have dr : Disjoint Y (Forces s U B) :=
        Set.disjoint_left.mpr fun _ hy hb ↦ (subY hy).2 (Or.inr hb)
      refine (cutOrder_le_finrank_project U _).trans
        ((extra s U con A B Y (subY.trans Set.sdiff_subset) dl dr).trans ?_)
      have := left.cut_le
      have := right.cut_le
      omega
    change Forest _ _ _ P
    have he := Set.union_sdiff_cancel sub
    rw [← he]
    exact mergeClasses Set.disjoint_sdiff_right mid rem
      (by rw [he]; exact (cut _ h).trans (by omega))

theorem triangleTrees : TriangleTrees := by
  intro M C _ _ U s k _ hn shape h
  have con := triangles s U shape
  let X := Forces s U Set.univ
  have left := roundClasses con (branchAtMost_width U)
  have right : Forest U s (3 * branchWidth U) Xᶜ := by
    apply assemble
    intro Y sub
    have bound := passive s U Set.univ Y (disjoint_compl_left.mono_left sub)
    rw [Set.univ_inter,cutOrder_univ] at bound
    exact (cutOrder_le_finrank_project U _).trans (bound.trans (Nat.zero_le _))
  have tree := mergeClasses disjoint_compl_right left right (by simp [cutOrder_univ])
  change Forest U s _ (X ∪ Xᶜ) at tree
  rw [Set.union_compl_self] at tree
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card C by omega)
  have root := tree.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨i,trivial⟩)
  suffices ∀ Y, ClassTree U s (3*branchWidth U) Y → ClassTree U s (3*k) Y from this _ root
  intro Y hy
  induction hy with
  | leaf i h' => exact .leaf i (by omega)
  | fork d l r h' ih it => exact .fork d ih it (by omega)

end GroupOptimization.GeneralDeltaIP.Astra.Disk

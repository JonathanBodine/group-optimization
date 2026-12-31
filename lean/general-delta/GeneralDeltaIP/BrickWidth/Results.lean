import GeneralDeltaChallenges.BrickWidth
import GeneralDeltaIP.Width.Basic
import GeneralDeltaIP.TangleClosure.Results
import GeneralDeltaIP.Trace.Basic
import GeneralDeltaIP.BlockWidthBundles.Results

/-! # Lower bounds from a tangle and from retained labels -/

namespace GroupOptimization.GeneralDeltaIP.Brick

open Binary Module Relations
open scoped Classical

theorem tangleWidth : TangleWidth := by
  intro E _ U w P tangle
  have small (S : Set E) (tree : Layout U w S) : P S := by
    induction tree with
    | @leaf S size _ =>
      rcases S.eq_empty_or_nonempty with eq | ⟨i,hi⟩
      · rw [eq]
        exact tangle.empty
      rw [Nat.card_coe_set_eq,Set.ncard_le_one_iff_subsingleton] at size
      rw [size.eq_singleton_of_mem hi]
      exact tangle.single i
    | fork _ left right cut ih it =>
      exact tangle.union left.cut_le right.cut_le ih it cut
  exact lt_of_not_ge fun low ↦ tangle.not_univ (small _ ((branchWidth_le_iff U w).mp low))

variable {E : Type} [Fintype E] (U : Space E) (S : Set E)

/-- The omitted labels add at most their rank on the opposite shore. -/
private theorem lift_cut (A : Set ↥(Sᶜ : Set E)) :
    cutOrder U (Subtype.val '' A) ≤ cutOrder (project U Sᶜ) A + S.ncard := by
  let i := (Subtype.val : ↥(Sᶜ : Set E) → E)
  have rank (X : Set ↥(Sᶜ : Set E)) :
      finrank (ZMod 2) (project U (i '' X)) = finrank (ZMod 2) (project (project U Sᶜ) X) := by
    have image : i '' X = Set.range (i ∘ (Subtype.val : X → ↥(Sᶜ : Set E))) := by
      ext x
      exact ⟨fun ⟨a,ha,h⟩ ↦ ⟨⟨a,ha⟩,h⟩,fun ⟨a,h⟩ ↦ ⟨a.val,a.property,h⟩⟩
    rw [image,Trace.finrank_project_range,project,project,← Submodule.map_comp]
    rfl
  have cover : (i '' A)ᶜ = i '' Aᶜ ∪ S := by
    ext e
    constructor
    · intro he
      by_cases hs : e ∈ S
      · exact Or.inr hs
      exact Or.inl ⟨⟨e,hs⟩,fun ha ↦ he ⟨_,ha,rfl⟩,rfl⟩
    rintro (⟨a,ha,rfl⟩ | hs) ⟨b,hb,eq⟩
    · exact ha (Subtype.val_injective eq ▸ hb)
    exact b.property (show i b ∈ S from eq.symm ▸ hs)
  have bound : finrank (ZMod 2) (project U S) ≤ S.ncard := by
    apply (Submodule.finrank_le _).trans
    rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  have left := cutOrder_add_finrank U (i '' A)
  rw [cover,rank] at left
  have right := cutOrder_add_finrank (project U Sᶜ) A
  have sub := finrank_project_submodular U (i '' Aᶜ) S
  rw [rank] at sub
  have mono := finrank_project_le U Sᶜ
  change cutOrder U (i '' A) ≤ _
  omega

private theorem lift_tree {w : ℕ} {A : Set ↥(Sᶜ : Set E)}
    (tree : Layout (project U Sᶜ) w A) : Layout U (w + S.ncard) (Subtype.val '' A) := by
  have cost (X) (cut : cutOrder (project U Sᶜ) X ≤ w) :=
    (lift_cut U S X).trans (Nat.add_le_add_right cut S.ncard)
  induction tree with
  | leaf size cut =>
    apply Layout.leaf _ (cost _ cut)
    rw [Nat.card_coe_set_eq] at size ⊢
    exact le_trans Set.ncard_image_le size
  | fork dis _ _ cut ih it =>
    rw [Set.image_union]
    refine Layout.fork ?_ ih it (by rw [← Set.image_union]; exact cost _ cut)
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact Set.disjoint_left.mp dis hx (Subtype.val_injective eq ▸ hy)

theorem reattach : Reattach := by
  intro E _ U S
  have other := lift_tree U S (branchAtMost_width (project U Sᶜ))
  rw [Set.image_univ,Subtype.range_coe] at other
  apply branchWidth_le_of_layout
  unfold BranchAtMost
  rw [← Set.union_compl_self S]
  refine .fork disjoint_compl_right (BlockWidth.small U S _ (Nat.le_add_left ..)) other ?_
  rw [Set.union_compl_self,cutOrder_univ]
  exact Nat.zero_le _

end GroupOptimization.GeneralDeltaIP.Brick

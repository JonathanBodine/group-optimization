import GeneralDeltaIP.BlockWidthBundles.Results
import GeneralDeltaIP.Width.Basic
import GeneralDeltaIP.BlockWidthExtra.Results
import GeneralDeltaIP.BlockWidthRound.Results

/-! # Placing each physical block in a marked layout -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.BlockWidth

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Device Mark Grid

variable {E M C : Type} {U : Space E} {V : Space M} {t : E → C} {s : M → C}
    {A B : Set M} {X Y : Set C} {b w : ℕ}

private theorem mono {V : Space M} (sub : A ⊆ B) :
    Forces s V A ⊆ Forces s V B := by
  rintro c ⟨x,hx,sub',hit⟩
  exact ⟨x,hx,sub'.trans sub,hit⟩

private theorem leafSet [Fintype M] (s : M → C) (V : Space M) (h : Nat.card A ≤ 1) :
    (Forces s V A).Subsingleton := by
  rw [Nat.card_coe_set_eq,Set.ncard_le_one_iff_subsingleton] at h
  rintro _ ⟨x,_,sx,i,hi,rfl⟩ _ ⟨y,_,sy,j,hj,rfl⟩
  exact congrArg s (h (sx hi) (sy hj))

theorem subtree : Subtree := by
  intro E M C _ _ _ U V t s b w size follow con A tree
  have charge (B : Set M) (cut : cutOrder V B ≤ w) :
      cutOrder U (t ⁻¹' Forces s V B) ≤ w :=
    (follow _).trans ((BlockWidth.round s V con B).trans cut)
  induction tree with
  | @leaf A one cut =>
    apply small
    rcases (Forces s V A).eq_empty_or_nonempty with eq|⟨i,hi⟩
    · simp [eq]
    have eq : Forces s V A = {i} := (leafSet s V one).eq_singleton_of_mem hi
    rw [eq]
    exact (size i).trans (Nat.le_add_right _ _)
  | @fork A B dis left right cut ih it =>
    let L := Forces s V A
    let R := Forces s V B
    let P := Forces s V (A ∪ B)
    have sub : L ∪ R ⊆ P :=
      Set.union_subset (mono Set.subset_union_left) (mono Set.subset_union_right)
    have cost : cutOrder U (t ⁻¹' L ∪ t ⁻¹' R) ≤ b + 3*w := by
      refine (cutOrder_union_le U _ _).trans ((Nat.add_le_add (charge _ left.cut_le)
        (charge _ right.cut_le)).trans ?_)
      omega
    have mid := Layout.fork ((con A B dis).preimage t) ih it cost
    have rem : Layout U (b + 3*w) (t ⁻¹' (P \ (L ∪ R))) := by
      refine bundles U t _ b (3*w) size ?_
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
    change Layout U _ (t ⁻¹' P)
    rw [← eq]
    refine .fork ?_ mid rem ?_
    · rw [← Set.preimage_union]
      exact Set.disjoint_sdiff_right.preimage t
    rw [eq]
    exact (charge _ cut).trans (by omega)

theorem transfer : Transfer := by
  intro E M C _ _ _ U V t s b size follow con
  let X := Forces s V Set.univ
  let w := branchWidth V
  have left := subtree U V t s b w size follow con _ (branchAtMost_width V)
  have right : Layout U (b + 3*w) (t ⁻¹' Xᶜ) := by
    refine bundles U t Xᶜ b (3*w) size ?_
    intro Y sub
    have dis : Disjoint Y X := disjoint_compl_left.mono_left sub
    have bound := passive s V Set.univ Y dis
    rw [Set.univ_inter,cutOrder_univ] at bound
    exact (follow Y).trans ((cutOrder_le_finrank_project V _).trans
      (bound.trans (Nat.zero_le _)))
  apply branchWidth_le_of_layout
  unfold BranchAtMost
  rw [← Set.union_compl_self (t ⁻¹' X)]
  refine .fork disjoint_compl_right left right ?_
  rw [Set.union_compl_self,cutOrder_univ]
  exact Nat.zero_le _

end GroupOptimization.GeneralDeltaIP.BlockWidth

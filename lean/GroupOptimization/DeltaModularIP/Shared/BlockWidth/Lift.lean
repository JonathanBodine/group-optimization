import GroupOptimization.DeltaModularIP.Shared.BlockWidth.Cells
import GroupOptimization.DeltaModularIP.Shared.QuotientDevice.QuotientRank

/-! # Rank bounds for marks outside the forced cells -/

namespace GroupOptimization.DeltaModularIP.Shared.BlockWidth

open Binary Module Mark Replication
open scoped Classical

theorem passive :
    open Finset Matrix Function Cap Saturation in
    open Relations Block Device Grid in
    ∀ {M C : Type} [Fintype M] (s : M → C) (V : Space M) (A : Set M) (X : Set C),
      Disjoint X (Forces s V A) → rk V (A ∩ s ⁻¹' X) ≤ cutOrder V A := by
  intro M C _ s V A X dis
  let S := A ∩ s ⁻¹' X
  let f := read (ZMod 2) (fun i : S ↦ (⟨i.val,i.property.1⟩ : A))
  have sub : sectionSpace V A ≤ project V A ⊓ LinearMap.ker f := by
    refine le_inf (sectionSpace_le_project V A) ?_
    intro y hy
    obtain ⟨z,hz,zero,rfl⟩ := mem_sectionSpace.mp hy
    have sup : Function.support z ⊆ A := by
      intro i hi
      exact not_not.mp fun out ↦ hi (congrFun zero ⟨i,out⟩)
    apply LinearMap.mem_ker.mpr
    funext i
    change z i.val = 0
    by_contra ne
    exact Set.disjoint_left.mp dis i.property.2 ⟨z,hz,sup,i.val,ne,rfl⟩
  have image : (project V A).map f = project V S := by
    rw [project,← Submodule.map_comp]
    rfl
  have rank := finrank_map_add_finrank_inf_ker (project V A) f
  rw [image,← cutOrder_add_finrank_sectionSpace V A] at rank
  apply Nat.le_of_add_le_add_right (b := finrank (ZMod 2) (sectionSpace V A))
  exact (Nat.add_le_add_left (Submodule.finrank_mono sub) _).trans_eq rank

theorem extra :
    open Finset Matrix Function Cap Saturation in
    open Relations Block Device Grid in
    ∀ {M C : Type} [Fintype M] (s : M → C) (V : Space M), Consistent s V →
      ∀ (A B : Set M) (X : Set C), X ⊆ Forces s V (A ∪ B) →
      Disjoint X (Forces s V A) → Disjoint X (Forces s V B) →
      rk V (s ⁻¹' X) ≤ cutOrder V A + cutOrder V B + cutOrder V (A ∪ B) := by
  intro M C _ s V consistent A B X sub left right
  have outside := passive s V (A ∪ B)ᶜ X
    ((consistent _ _ disjoint_compl_right).mono_left sub)
  rw [cutOrder_compl] at outside
  have union (S T : Set M) : rk V (S ∪ T) ≤ rk V S + rk V T :=
    (Nat.le_add_right ..).trans (finrank_project_submodular V S T)
  have split : s ⁻¹' X = (A ∩ s ⁻¹' X) ∪ (B ∩ s ⁻¹' X) ∪ ((A ∪ B)ᶜ ∩ s ⁻¹' X) := by
    rw [← Set.union_inter_distrib_right,← Set.union_inter_distrib_right,
      Set.union_compl_self,Set.univ_inter]
  rw [split]
  exact (union _ _).trans (Nat.add_le_add
    ((union _ _).trans (Nat.add_le_add (passive s V A X left) (passive s V B X right))) outside)

end GroupOptimization.DeltaModularIP.Shared.BlockWidth

/-! # Rounding a separation to whole blocks -/

namespace GroupOptimization.DeltaModularIP.Shared.BlockWidth

open Device Pair Function Relations

/-- The majority assignment for one shore separates its forced blocks
from those forced by any disjoint set. -/
theorem triangles :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Replication Block Mark Grid in
    ∀ {M C : Type} (s : M → C) (V : Space M),
      (∀ c, Shape V (fiber s c)) → Consistent s V := by
  intro M C s V shape A B dis
  obtain ⟨X,left,right⟩ := majority s V shape A
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,sx,i,hi,rfl⟩ ⟨y,hy,sy,j,hj,eq⟩
  have inside : s i ∈ X := left x hx sx hi
  have away : support y ⊆ Aᶜ := fun _ h ↦ fun hit ↦ Set.disjoint_left.mp dis hit (sy h)
  exact right y hy away hj (show s j ∈ X from eq.symm ▸ inside)

/-- Rounding preserves all supported words on either side, so the sum
of the two supported subspaces can only grow. -/
theorem round :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Replication Block Mark Grid in
    ∀ {M C : Type} [Fintype M] (s : M → C) (V : Space M), Consistent s V →
      ∀ A : Set M, cutOrder V (s ⁻¹' Forces s V A) ≤ cutOrder V A := by
  intro M C _ s V consistent A
  let X := s ⁻¹' Forces s V A
  have left : onSet V A ≤ onSet V X := by
    intro x hx
    obtain ⟨mem,sub⟩ := mem_onSet.mp hx
    exact mem_onSet.mpr ⟨mem,fun i hi ↦ ⟨x,mem,sub,i,hi,rfl⟩⟩
  have right : onSet V Aᶜ ≤ onSet V Xᶜ := by
    intro y hy
    obtain ⟨mem,sub⟩ := mem_onSet.mp hy
    refine mem_onSet.mpr ⟨mem,fun j hj hit ↦ ?_⟩
    exact Set.disjoint_left.mp (consistent A Aᶜ disjoint_compl_right) hit
      ⟨y,mem,sub,j,hj,rfl⟩
  have sub : Cuts.sides V A ≤ Cuts.sides V X := sup_le_sup left right
  have := Submodule.finrank_mono sub
  have := Cuts.rank V A
  have := Cuts.rank V X
  change Binary.cutOrder V X ≤ _
  omega

end GroupOptimization.DeltaModularIP.Shared.BlockWidth

/-! # Placing each physical block in a marked layout -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.BlockWidth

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

theorem subtree :
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (U : Space E) (V : Space M) (t : E → C) (s : M → C) (b w : ℕ),
      Bound t b → Follows t s U V → Consistent s V →
      ∀ A : Set M, Layout V w A → Layout U (b + 3*w) (t ⁻¹' Forces s V A) := by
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

theorem transfer :
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (U : Space E) (V : Space M) (t : E → C) (s : M → C) (b : ℕ),
      Bound t b → Follows t s U V → Consistent s V →
        branchWidth U ≤ b + 3 * branchWidth V := by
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

end GroupOptimization.DeltaModularIP.Shared.BlockWidth

end

/-! # Cut order on the cells retained by a projection -/

namespace GroupOptimization.DeltaModularIP.Shared.BlockWidth

open Binary Grid Mark Module
open scoped Classical

theorem withinCut :
    open Finset Matrix Function Cap Saturation in
    open Relations Replication Block Device in
    ∀ {E C : Type} [Fintype E] (U : Space E) (t : E → C) (X A : Set C),
      cutOrder (project U (t ⁻¹' X)) (within t X ⁻¹' A) =
        overlap U (t ⁻¹' (X ∩ A)) (t ⁻¹' (X ∩ Aᶜ)) := by
  intro E C _ U t X A
  have rank (B : Set C) :
      finrank (ZMod 2) (project (project U (t ⁻¹' X)) (within t X ⁻¹' B)) =
        rk U (t ⁻¹' (X ∩ B)) := by
    let f : ↥(within t X ⁻¹' B) → E := fun i ↦ i.val.val
    have image : t ⁻¹' (X ∩ B) = Set.range f := by
      ext i
      constructor
      · rintro ⟨hi,hb⟩
        exact ⟨⟨⟨i,hi⟩,hb⟩,rfl⟩
      rintro ⟨j,rfl⟩
      exact ⟨j.val.property,j.property⟩
    rw [rk,image,Trace.finrank_project_range,project,project,← Submodule.map_comp]
    rfl
  have cover : t ⁻¹' (X ∩ A) ∪ t ⁻¹' (X ∩ Aᶜ) = t ⁻¹' X := by
    rw [← Set.preimage_union,← Set.inter_union_distrib_left,Set.union_compl_self,Set.inter_univ]
  rw [cutOrder,overlap,cover,rank A,← Set.preimage_compl,rank Aᶜ]
  rfl

end GroupOptimization.DeltaModularIP.Shared.BlockWidth

/-! # Transfer of branch-width on an interior collection of parts -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.BlockWidth

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Device Mark Grid

variable {E M C : Type} {U : Space E} {V : Space M} {t : E → C} {s : M → C}
    {A B : Set M} {X Y : Set C} {b w : ℕ}

theorem restrict :
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (U : Space E) (V : Space M) (t : E → C) (s : M → C) (X : Set C) (b : ℕ),
      (∀ i ∈ X, (fiber t i).ncard ≤ b) → QuotientDevice.Same t s U V →
      (∀ i, Shape V (fiber s i)) →
        branchWidth (project U (t ⁻¹' X)) ≤ b + 3 * branchWidth (project V (s ⁻¹' X)) := by
  intro E M C _ _ _ U V t s X b sizes same shapes
  apply transfer _ _ (within t X) (within s X) b (withinSize t X b sizes)
  · intro A
    rw [withinCut,withinCut]
    exact (same _ _ (disjoint_compl_right.mono Set.inter_subset_right
      Set.inter_subset_right)).le
  exact triangles _ _ (withinCells V s X shapes)

theorem onPieces :
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (U : Space E) (t : E → C) (s : M → C) (f : Bits E →ₗ[ZMod 2] Bits M),
      QuotientDevice.Clean U t → QuotientDevice.Shows U t s f → ∀ X : Set C, ∀ b,
      (∀ i ∈ X, (fiber t i).ncard ≤ b) →
        branchWidth (project U (t ⁻¹' X)) ≤ b + 3 * branchWidth (project (U.map f) (s ⁻¹' X)) := by
  intro E M C _ _ _ U t s f clean shows X b sizes
  have fr := QuotientDevice.frameOn U t s f clean shows
  have equal := (QuotientDevice.both U t s f shows).1
  apply restrict U _ t s X b sizes equal
  exact fun i ↦ (fr.shape i).mono (Submodule.map_mono (QuotientDevice.le_product U t))

end GroupOptimization.DeltaModularIP.Shared.BlockWidth

end

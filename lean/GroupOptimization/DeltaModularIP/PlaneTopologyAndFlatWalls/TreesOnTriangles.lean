import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ProjectionRanks
import GroupOptimization.DeltaModularIP.Shared.BlockWidth.Lift

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

section

open Shared.BlockWidth

variable {J I : Type} [Fintype J] [Fintype I] {V : BinarySpace J} {tag : J → I}

omit [Fintype J] [Fintype I] in
private theorem treesOnTriangles_aux_join {w : ℕ} {S T : Set I}
    (left : S.Nonempty → ClassTree V tag w S)
    (right : T.Nonempty → ClassTree V tag w T)
    (hd : Disjoint S T) (hc : conn V (tag ⁻¹' (S ∪ T)) ≤ w) :
    (S ∪ T).Nonempty → ClassTree V tag w (S ∪ T) := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simpa using right
  rcases T.eq_empty_or_nonempty with rfl | ht
  · simpa using left
  exact fun _ ↦ .fork (left hs) (right ht) hd hc

omit [Fintype J] in
private theorem treesOnTriangles_aux_small {w : ℕ} (S : Set I)
    (h : ∀ X ⊆ S, conn V (tag ⁻¹' X) ≤ w) : S.Nonempty → ClassTree V tag w S := by
  induction S, S.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert i S hi _ ih =>
    have le := Set.subset_insert i S
    have hc := h _ Set.Subset.rfl
    have hl := h {i} (Set.singleton_subset_iff.mpr (Set.mem_insert i S))
    rw [← Set.singleton_union] at hc ⊢
    exact treesOnTriangles_aux_join (fun _ ↦ .leaf i hl)
      (ih fun X hx ↦ h X (hx.trans le)) (Set.disjoint_singleton_left.mpr hi) hc

private theorem treesOnTriangles_aux_layout (h : Consistent tag V) (k w : ℕ) (hw : 3*k ≤ w)
    (A : Set J) (tree : Shared.Binary.Layout V k A) :
    (Forces tag V A).Nonempty → ClassTree V tag w (Forces tag V A) := by
  have charge (B : Set J) (hb : Shared.Binary.cutOrder V B ≤ k) :
      Shared.Binary.cutOrder V (tag ⁻¹' Forces tag V B) ≤ k :=
    (Shared.BlockWidth.round tag V h B).trans hb
  induction tree with
  | @leaf A one cut =>
    intro hn
    rw [Nat.card_coe_set_eq,Set.ncard_le_one_iff_subsingleton] at one
    have hs : (Forces tag V A).Subsingleton := by
      rintro _ ⟨x,_,sx,i,hi,rfl⟩ _ ⟨y,_,sy,j,hj,rfl⟩
      exact congrArg tag (one (sx hi) (sy hj))
    obtain ⟨i,hi⟩ := hn
    have hc := charge A cut
    rw [hs.eq_singleton_of_mem hi] at hc ⊢
    exact .leaf i (by rw [conn_eq]; omega)
  | @fork A B dis left right cut ih it =>
    let L := Forces tag V A
    let R := Forces tag V B
    let P := Forces tag V (A ∪ B)
    have sub : L ∪ R ⊆ P := by
      rintro c (⟨x,hx,sx,hc⟩ | ⟨x,hx,sx,hc⟩)
      · exact ⟨x,hx,sx.trans Set.subset_union_left,hc⟩
      exact ⟨x,hx,sx.trans Set.subset_union_right,hc⟩
    have cost : conn V (tag ⁻¹' (L ∪ R)) ≤ w := by
      rw [conn_eq,Set.preimage_union]
      exact (Shared.Binary.cutOrder_union_le V _ _).trans
        ((Nat.add_le_add (charge _ left.cut_le) (charge _ right.cut_le)).trans (by omega))
    have mid := treesOnTriangles_aux_join ih it (h A B dis) cost
    have rem : (P \ (L ∪ R)).Nonempty → ClassTree V tag w (P \ (L ∪ R)) := by
      apply treesOnTriangles_aux_small
      intro X hx
      have dl : Disjoint X L := Set.disjoint_left.mpr fun _ hi hl ↦ (hx hi).2 (.inl hl)
      have dr : Disjoint X R := Set.disjoint_left.mpr fun _ hi hr ↦ (hx hi).2 (.inr hr)
      have rank : conn V (tag ⁻¹' X) ≤ rankOn V (tag ⁻¹' X) := by
        rw [(projectionRanks V _).2.1,← projectionRanks_aux_forms]
        exact Submodule.finrank_mono inf_le_left
      refine rank.trans ((extra tag V h A B X (hx.trans Set.sdiff_subset) dl dr).trans ?_)
      have := left.cut_le
      have := right.cut_le
      omega
    change P.Nonempty → ClassTree V tag w P
    rw [← Set.union_sdiff_cancel sub]
    apply treesOnTriangles_aux_join mid rem Set.disjoint_sdiff_right
    rw [Set.union_sdiff_cancel sub,conn_eq]
    exact (charge _ cut).trans (by omega)

end

/-- Lemma D.17 (Trees on triangles). For a partition into singletons and
zero-sum triples, branch-width at most k gives a cubic tree on the classes
with every cut of connectivity at most 4k. -/
theorem treesOnTriangles {J I : Type} [Fintype J] [Fintype I] (V : BinarySpace J)
    (tag : J → I) (onto : Surjective tag) (many : 2 ≤ Nat.card I)
    (classes : ∀ i, let T := tag ⁻¹' {i}
                    T.ncard = 1 ∨ (T.ncard = 3 ∧ ∀ x ∈ V, ∑ e ∈ T.toFinset, x e = 0))
    (k : ℕ) (width : branchWidth V ≤ k) :
    ClassTree V tag (4*k) Set.univ := by
  have consistent := Shared.BlockWidth.triangles tag V (by
    intro i
    let T := tag ⁻¹' {i}
    rcases classes i with small | ⟨card,zero⟩
    · exact .inl (Set.ncard_le_one_iff_subsingleton.mp small.le)
    have ht : Fintype.card T = 3 := by
      rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
      exact card
    let e := (Fintype.equivFinOfCardEq ht).symm
    let f : Fin 3 → J := fun j ↦ (e j).val
    refine .inr ⟨f,Subtype.val_injective.comp e.injective,?_,?_⟩
    · ext j
      refine ⟨by rintro ⟨k,rfl⟩; exact (e k).property,fun hj ↦ ?_⟩
      obtain ⟨k,hk⟩ := e.surjective ⟨j,hj⟩
      exact ⟨k,congrArg Subtype.val hk⟩
    intro x hx
    have eq : ∑ j, x (f j) = ∑ j : T, x j := Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [Fin.sum_univ_three,Finset.sum_set_coe (f := x)] at eq
    exact eq.trans (zero x hx))
  rw [branchWidth_eq] at width
  have tree := (Shared.Binary.branchWidth_le_iff V k).mp width
  let X := Shared.BlockWidth.Forces tag V Set.univ
  have left := treesOnTriangles_aux_layout consistent k (4*k) (by omega) _ tree
  have right : Xᶜ.Nonempty → ClassTree V tag (4*k) Xᶜ := by
    apply treesOnTriangles_aux_small
    intro Y hy
    have h := Shared.BlockWidth.passive tag V Set.univ Y
      (disjoint_compl_left.mono_left hy)
    rw [Set.univ_inter,Shared.Binary.cutOrder_univ] at h
    rw [conn_eq]
    exact (Shared.Binary.cutOrder_le_finrank_project V _).trans (h.trans (Nat.zero_le _))
  obtain ⟨i⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card I)).1
  have hn : (Set.univ : Set I).Nonempty := ⟨i,Set.mem_univ _⟩
  rw [← Set.union_compl_self X] at hn ⊢
  exact treesOnTriangles_aux_join left right disjoint_compl_right (by
    rw [Set.union_compl_self,Set.preimage_univ,conn_eq,Shared.Binary.cutOrder_univ]
    exact Nat.zero_le _) hn

end GroupOptimization.DeltaModularIP
end

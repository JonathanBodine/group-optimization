import GeneralDeltaIP.GridPickCells.Rectangle

/-! # Coherent cells witnessing variation on the two endpoints of every pair -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Function
open scoped Classical

namespace Picking

variable {E : Type} [Fintype E] {M : E → Set E} {L : Set E × Set E → Set E}
    {Q : Set (Set E)} {a : ℕ}

theorem codes (small : FewCells M L Q a) :
    ∃ s : Set E → Fin a → Set E, ∀ C ∈ Q, ∀ e, Visible M (nonincident L Q C) C e →
      ∃ i, varies M (cellAt M (nonincident L Q C) C (s C i)) e := by
  have one (C : Set E) : ∃ s : Fin a → Set E, C ∈ Q →
      ∀ e, Visible M (nonincident L Q C) C e →
        ∃ i, varies M (cellAt M (nonincident L Q C) C (s i)) e := by
    by_cases c : C ∈ Q
    · let T := patternsAt M (nonincident L Q C) C
      have existsIndex : Nonempty (T ↪ Fin a) := by
        apply Embedding.nonempty_of_card_le
        rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
        exact small C c
      obtain ⟨index⟩ := existsIndex
      refine ⟨extend index Subtype.val (fun _ ↦ ∅),?_⟩
      rintro _ e ⟨t,ht,hit⟩
      exact ⟨index ⟨t,ht⟩,by rw [index.injective.extend_apply]; exact hit⟩
    exact ⟨fun _ ↦ ∅,fun h ↦ (c h).elim⟩
  choose s ok using one
  exact ⟨s,ok⟩

omit [Fintype E] in
theorem constant {C I s : Set E} {e : E} (he : e ∈ I) :
    ¬ varies M (cellAt M I C s) e := by
  rintro ⟨⟨x,⟨_,hx⟩,yes⟩,y,⟨_,hy⟩,no⟩
  have mem : e ∈ signsAt M I y := (hx.trans hy.symm).subset ⟨he,yes⟩
  exact no mem.2

end Picking

theorem pickCells : PickCells := by
  intro a l r pos hl hr
  obtain ⟨m,pick⟩ := rectangle (a*a) l r (Nat.mul_pos pos pos) hl hr
  refine ⟨m,?_⟩
  intro E _ Q M L many small visible
  obtain ⟨s,encode⟩ := Picking.codes small
  let cell := fun C i ↦ cellAt M (nonincident L Q C) C (s C i)
  have colorable (C D : Set E) : ∃ p : Fin a × Fin a, (C,D) ∈ tests Q →
      ∃ e ∈ L (C,D), varies M (cell C p.1) e ∧ varies M (cell D p.2) e := by
    by_cases h : (C,D) ∈ tests Q
    · obtain ⟨e,he,left,right⟩ := visible C h.1 D h.2.1 h.2.2
      obtain ⟨i,hi⟩ := encode C h.1 e left
      obtain ⟨j,hj⟩ := encode D h.2.1 e right
      exact ⟨(i,j),fun _ ↦ ⟨e,he,hi,hj⟩⟩
    exact ⟨(⟨0,pos⟩,⟨0,pos⟩),fun pair ↦ (h pair).elim⟩
  choose tag witnesses using colorable
  obtain ⟨A,aq,B,bq,sep,left,right,k,same⟩ :=
    pick Q (fun C D ↦ finProdFinEquiv (tag C D)) many
  let p : Fin a × Fin a := finProdFinEquiv.symm k
  let code := fun C ↦ if C ∈ A then p.1 else p.2
  let W := fun C ↦ cell C (code C)
  have edges (C : Set E) (c : C ∈ A) (D : Set E) (d : D ∈ B) :
      ∃ e ∈ used L Q, varies M (W C) e ∧ varies M (W D) e ∧
        ∀ J ∈ A ∪ B, J ≠ C → J ≠ D → ¬ varies M (W J) e := by
    have pair : (C,D) ∈ tests Q := ⟨aq c,bq d,fun eq ↦
      Set.disjoint_left.mp sep c ((show D = C from eq.symm) ▸ d)⟩
    have eq : tag C D = p := finProdFinEquiv.injective
      ((same C c D d).trans (finProdFinEquiv.apply_symm_apply k).symm)
    obtain ⟨e,he,vc,vd⟩ := witnesses C D pair
    rw [eq] at vc vd
    have lc : code C = p.1 := ite_eq_left c
    have rd : code D = p.2 := ite_eq_right (Set.disjoint_right.mp sep d)
    refine ⟨e,⟨L (C,D),⟨(C,D),pair,rfl⟩,he⟩,?_,?_,?_⟩
    · unfold W
      rwa [lc]
    · unfold W
      rwa [rd]
    intro J _ jc jd
    have test : (C,D) ∈ tests (Q \ {J}) := ⟨⟨aq c,jc.symm⟩,⟨bq d,jd.symm⟩,pair.2.2⟩
    exact Picking.constant (show e ∈ nonincident L Q J from ⟨L (C,D),⟨(C,D),test,rfl⟩,he⟩)
  refine ⟨A,B,W,left,right,Set.union_subset aq bq,sep,?_,edges⟩
  intro C c
  refine ⟨fun _ hx ↦ hx.1,?_⟩
  rcases c with c|c
  · obtain ⟨D,d⟩ := (Set.ncard_pos B.toFinite).mp (by omega)
    obtain ⟨_,_,v,_⟩ := edges C c D d
    exact v.1.mono Set.inter_subset_left
  obtain ⟨D,d⟩ := (Set.ncard_pos A.toFinite).mp (by omega)
  obtain ⟨_,_,_,v,_⟩ := edges D d C c
  exact v.1.mono Set.inter_subset_left

end GroupOptimization.GeneralDeltaIP.Grid

import GeneralDeltaIP.AstraRegular.GridMasks

/-! # Visibility and coherent cell selection -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

namespace Choice


variable {T : Type} [Fintype T] {n d : ℕ} {P : Set T}

def values (x : Fin n → P) : Set T := Set.range fun i ↦ (x i).val

omit [Fintype T] in
theorem count (x : Fin n → P) : (values x).ncard ≤ n := by
  unfold values
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_surjective (Set.rangeFactorization _)
    Set.rangeFactorization_surjective).trans_eq (Nat.card_fin _)

theorem avoid (bad : (Fin n → P) → Set T) (bound : ∀ y, (bad y).ncard ≤ d)
    (large : (n+1)*d < P.ncard) :
    ∃ x : Fin (n+1) → P, ∀ i, (x i).val ∉ bad (x ∘ i.succAbove) := by
  by_contra! no
  choose atPos fails using no
  have index (y : Fin n → P) : Nonempty (bad y ↪ Fin d) := by
    apply Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact bound y
  let idx := fun y ↦ (index y).some
  have compat {u v : Fin n → P} (eq : u = v) (t : T) (hu : t ∈ bad u) (hv : t ∈ bad v) :
      idx u ⟨t,hu⟩ = idx v ⟨t,hv⟩ := by subst v; rfl
  let tag (i : Fin (n+1)) (x : Fin (n+1) → P) (h : (x i).val ∈ bad (x ∘ i.succAbove)) :=
    idx (x ∘ i.succAbove) ⟨(x i).val,h⟩
  have decode (i : Fin (n+1)) (x y : Fin (n+1) → P)
      (hx : (x i).val ∈ bad (x ∘ i.succAbove))
      (hy : (y i).val ∈ bad (y ∘ i.succAbove))
      (rest : x ∘ i.succAbove = y ∘ i.succAbove) (same : tag i x hx = tag i y hy) : x = y := by
    funext j
    by_cases eq : j = i
    · subst j
      have mem : (x i).val ∈ bad (y ∘ i.succAbove) := rest ▸ hx
      unfold tag at same
      rw [compat rest _ hx mem] at same
      have base := Subtype.ext_iff.mp ((idx _).injective same)
      exact Subtype.ext base
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq eq
    exact congrFun rest k
  let code (x : Fin (n+1) → P) :=
    (atPos x, x ∘ (atPos x).succAbove, tag (atPos x) x (fails x))
  have inj : Injective code := by
    intro x y eq
    have same : atPos x = atPos y := congrArg Prod.fst eq
    have mem : (x (atPos y)).val ∈ bad (x ∘ (atPos y).succAbove) := same ▸ fails x
    have reform : code x = (atPos y,x ∘ (atPos y).succAbove,tag (atPos y) x mem) := by
      simp only [code,same]
    rw [reform] at eq
    exact decode _ _ _ mem (fails y) (congrArg (fun v ↦ v.2.1) eq)
      (congrArg (fun v ↦ v.2.2) eq)
  have le := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, pow_succ] at le
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at large
  have pos : 0 < Fintype.card P := by omega
  exact (Nat.mul_lt_mul_of_pos_left large (pow_pos pos n)).not_ge
    (le.trans_eq (by ring))

end Choice

end

section

open Choice in
theorem avoidChoice : AvoidChoice := by
  intro T _ P B m d bound large
  cases m with
  | zero => exact ⟨∅,Set.empty_subset _,Set.ncard_empty _,fun _ h ↦ h.elim⟩
  | succ n =>
    let bad (y : Fin n → P) := values y ∪ B (values y)
    have small (y : Fin n → P) : (bad y).ncard ≤ n+1+d := by
      have sub : values y ⊆ P := Set.range_subset_iff.mpr fun i ↦ (y i).property
      have size := (Choice.count y).trans (Nat.le_succ _)
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add size (bound _ sub size))
    obtain ⟨x,good⟩ := Choice.avoid bad small large
    have fresh (i) : (x i).val ∉ values (x ∘ i.succAbove) :=
      fun hit ↦ good i (.inl hit)
    have inj : Function.Injective (fun i ↦ (x i).val) := by
      intro i j eq
      by_contra ne
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm ne)
      exact fresh i ⟨k,eq.symm⟩
    refine ⟨values x,Set.range_subset_iff.mpr fun i ↦ (x i).property,?_,?_⟩
    · rw [values,Set.ncard_range_of_injective inj,Nat.card_fin]
    rintro _ ⟨i,rfl⟩
    have eq : values x \ {(x i).val} = values (x ∘ i.succAbove) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨⟨j,rfl⟩,out⟩
        have ne : j ≠ i := fun same ↦ out (by rw [same]; exact rfl)
        obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ne
        exact ⟨k,rfl⟩
      rintro _ ⟨k,rfl⟩
      exact ⟨⟨i.succAbove k,rfl⟩,fun same ↦ i.succAbove_ne k (inj same)⟩
    rw [eq]
    exact fun hit ↦ good i (.inr hit)

end

section

theorem invisibleCount [Fintype 𝕜] : InvisibleCount 𝕜 := by
  intro E _ U Y C L I M sub desc ind
  let A := {e ∈ L | ¬ Visible M I C e}
  choose rep inside val using fun s : patternsAt M I C ↦
    (show ∃ x ∈ C, signsAt M I x = s.val from s.property)
  let code (e : A) (s : patternsAt M I C) := M e (rep s)
  have agrees (e : A) (x : E) (hx : x ∈ C) :
      M e x = code e ⟨_,x,hx,rfl⟩ := by
    let s : patternsAt M I C := ⟨_,x,hx,rfl⟩
    by_contra bad
    exact e.property.2 ⟨s,s.property,x,⟨hx,rfl⟩,rep s,⟨inside s,val s⟩,bad⟩
  have full : project (center U (Y \ C)) L = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact ind
  have inj : Function.Injective code := by
    intro e i eq
    have test : Pi.single (⟨e,e.property.1⟩ : L) (1 : 𝕜) ∈ project (center U (Y \ C)) L :=
      full.ge Submodule.mem_top
    obtain ⟨x,hx,values⟩ := mem_project.mp test
    have same : x e = x i := by
      rw [desc.pin e.property.1 sub hx,desc.pin i.property.1 sub hx]
      apply Bad.equal_on
      intro j hj
      rw [Pi.mul_apply,Pi.mul_apply,agrees e j hj,agrees i j hj,eq]
    have left : x e = 1 := by
      simpa using congrFun values ⟨e,e.property.1⟩
    by_contra ne
    have diff : (⟨i,i.property.1⟩ : L) ≠ ⟨e,e.property.1⟩ :=
      fun h ↦ ne (Subtype.ext (congrArg (fun t : L ↦ t.val) h.symm))
    have right : x i = 0 := by
      simpa [diff] using congrFun values ⟨i,i.property.1⟩
    exact one_ne_zero (left.symm.trans (same.trans right))
  have bound := Fintype.card_le_of_injective code inj
  rw [Fintype.card_fun] at bound
  simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,A] using bound

end

section

theorem masksSmall : MasksSmall 𝕜 := by
  intro n a c m sparse
  let d := a * (m*m*c)
  refine ⟨m*(m+d)+1,?_⟩
  intro E _ U P L M exc dir assign desc many
  let bad (S : Set (Set E)) := {C ∈ P | a < (patternsAt M (used L S) C).ncard}
  have small (S : Set (Set E)) (sub : S ⊆ P) (few : S.ncard ≤ m) : (bad S).ncard ≤ d :=
    (cellDensity n a sparse U P _ M exc dir (desc.subset (used_mono L sub))).trans
      (Nat.mul_le_mul_left a (Masks.used_bound assign sub few))
  obtain ⟨Q,inc,num,ok⟩ := avoidChoice P bad m d small many
  exact ⟨Q,inc,num,fun C hc ↦ le_of_not_gt fun lt ↦ ok C hc ⟨inc hc,lt⟩⟩

theorem seeBoth [Fintype 𝕜] : SeeBoth 𝕜 := by
  intro E _ U P Q L M a c assign desc sub few large C hc D hd ne
  have pair : (C,D) ∈ tests P := ⟨sub hc,sub hd,ne⟩
  have cols := assign.cols _ pair
  have inc : L (C,D) ⊆ used L P :=
    Set.subset_sUnion_of_mem (Set.mem_image_of_mem L pair)
  let bad (A : Set E) := {e ∈ L (C,D) | ¬ Visible M (nonincident L Q A) A e}
  have size (A : Set E) (ha : A ∈ Q)
      (ind : rk (center U ((⋃₀ P) \ A)) (L (C,D)) = (L (C,D)).ncard) :
      (bad A).ncard ≤ Fintype.card 𝕜 ^ a :=
    (invisibleCount U _ A _ (nonincident L Q A) M (Set.subset_sUnion_of_mem (sub ha))
      (desc.subset inc) ind).trans (Nat.pow_le_pow_right (Fintype.card_pos (α := 𝕜)) (few A ha))
  have low := (Set.ncard_union_le (bad C) (bad D)).trans
    (Nat.add_le_add (size C hc cols.first) (size D hd cols.last))
  have miss : ¬ L (C,D) ⊆ bad C ∪ bad D := by
    intro cover
    have limit := (Set.ncard_le_ncard cover).trans low
    rw [assign.size _ pair,← two_mul] at limit
    exact large.not_ge limit
  obtain ⟨e,he,out⟩ := Set.not_subset.mp miss
  exact ⟨e,he,by_contra fun fail ↦ out (.inl ⟨he,fail⟩),
    by_contra fun fail ↦ out (.inr ⟨he,fail⟩)⟩

end

section

private theorem single_color {T K : Type} [Fintype T] [Fintype K] [Nonempty K]
    (P : Set T) (color : T → K) (d : ℕ) (many : Fintype.card K * d ≤ P.ncard) :
    ∃ A ⊆ P, A.ncard = d ∧ ∃ i, ∀ x ∈ A, color x = i := by
  have size : (univ : Finset K).card * d ≤ P.toFinset.card := by
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,card_univ]
    exact many
  obtain ⟨i,_,large⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := color) (fun _ _ ↦ mem_univ _) univ_nonempty size
  obtain ⟨A,sub,num⟩ := exists_subset_card_eq large
  exact ⟨A,fun _ hx ↦ Set.mem_toFinset.mp (mem_filter.mp (sub hx)).1,
    (Set.ncard_coe_finset _).trans num,i,fun _ hx ↦ (mem_filter.mp (sub hx)).2⟩

theorem rectangle : Rectangle := by
  intro a l r pos _ _
  let _ : Nonempty (Fin a) := ⟨⟨0,pos⟩⟩
  refine ⟨a*l + a^(a*l)*r,?_⟩
  intro T _ P color many
  obtain ⟨X,sub,count⟩ := Set.exists_subset_card_eq (show a*l ≤ P.ncard by omega)
  let vector := fun y (x : X) ↦ color x.val y
  have size : Fintype.card (X → Fin a) * r ≤ (P \ X).ncard := by
    rw [Fintype.card_fun,Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,count]
    have parts := Set.ncard_inter_add_ncard_sdiff_eq_ncard P X
    rw [Set.inter_eq_right.mpr sub] at parts
    omega
  obtain ⟨B,rest,num,v,agree⟩ := single_color _ vector _ size
  let pick := fun x ↦ if h : x ∈ X then v ⟨x,h⟩ else (⟨0,pos⟩ : Fin a)
  obtain ⟨A,inside,card,i,same⟩ := single_color X pick l (by rw [Fintype.card_fin,count])
  refine ⟨A,inside.trans sub,B,rest.trans Set.sdiff_subset,?_,card,num,i,?_⟩
  · exact Set.disjoint_left.mpr fun _ ha hb ↦ (rest hb).2 (inside ha)
  intro x hx y hy
  have eq := same x hx
  rw [show pick x = v ⟨x,inside hx⟩ from dite_eq_left (inside hx)] at eq
  exact (congrFun (agree y hy) ⟨x,inside hx⟩).trans eq

end

section

namespace Picking

variable {E : Type} [Fintype E] {M : E → Bits 𝕜 E} {L : Set E × Set E → Set E}
    {Q : Set (Set E)} {a : ℕ}

theorem codes [Fintype 𝕜] (small : FewCells M L Q a) :
    ∃ s : Set E → Fin a → Bits 𝕜 E, ∀ C ∈ Q, ∀ e, Visible M (nonincident L Q C) C e →
      ∃ i, varies M (cellAt M (nonincident L Q C) C (s C i)) e := by
  have one (C : Set E) : ∃ s : Fin a → Bits 𝕜 E, C ∈ Q →
      ∀ e, Visible M (nonincident L Q C) C e →
        ∃ i, varies M (cellAt M (nonincident L Q C) C (s i)) e := by
    by_cases c : C ∈ Q
    · let T := patternsAt M (nonincident L Q C) C
      have existsIndex : Nonempty (T ↪ Fin a) := by
        apply Embedding.nonempty_of_card_le
        rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
        exact small C c
      obtain ⟨index⟩ := existsIndex
      refine ⟨extend index Subtype.val (fun _ ↦ 0),?_⟩
      rintro _ e ⟨t,ht,hit⟩
      exact ⟨index ⟨t,ht⟩,by rw [index.injective.extend_apply]; exact hit⟩
    exact ⟨fun _ ↦ 0,fun h ↦ (c h).elim⟩
  choose s ok using one
  exact ⟨s,ok⟩

omit [Fintype E] in
theorem constant {C I : Set E} {s : Bits 𝕜 E} {e : E} (he : e ∈ I) :
    ¬ varies M (cellAt M I C s) e := by
  rintro ⟨x,⟨_,hx⟩,y,⟨_,hy⟩,ne⟩
  exact ne (by simpa [signsAt,he] using congrFun (hx.trans hy.symm) e)

end Picking

theorem pickCells [Fintype 𝕜] : PickCells 𝕜 := by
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
    exact ⟨v.choose, v.choose_spec.1⟩
  obtain ⟨D,d⟩ := (Set.ncard_pos A.toFinite).mp (by omega)
  obtain ⟨_,_,_,v,_⟩ := edges D d C c
  exact ⟨v.choose, v.choose_spec.1⟩

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

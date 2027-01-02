import GroupOptimization.DeltaModularIP.GraphicHostReduction.CommonResidualSign
import GroupOptimization.DeltaModularIP.GraphicHostReduction.FindingSeparationsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open GraphicHost

section

open Shared.Schur Coordinates

variable {m ν : ℕ} {H : Host m} {X : Finset (Fin H.h)} (D : Coordinates H X ν)

theorem coordinatesAtASeparation_aux_wmem (η : ℤˣ) (j) : D.w j ∈ D.T η := by
  simp only [T,separatorColumns,List.mem_toFinset]
  split <;> simp [List.mem_ofFn]

private theorem coordinatesAtASeparation_aux_tmem (η : ℤˣ) {u} (hu : u ∈ D.T η) :
    u ∈ shared H X := by
  simp only [T,separatorColumns,List.mem_toFinset] at hu
  split at hu
  · simp only [List.mem_append,List.mem_singleton,List.mem_ofFn] at hu
    rcases hu with ⟨j,rfl⟩|rfl
    · exact D.inShared j
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    split
    · exact D.inShared j
    · exact Submodule.smul_mem _ _ (D.inShared j)
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hu
    exact D.inShared j

private theorem coordinatesAtASeparation_aux_units (Z : Side) (η : ℤˣ) :
    UnitColumns (D.plus Z η) := by
  let U := (Z.labels X).image (overQ H.C).col ∪ D.T η
  let a : Fin (privateSize H X ν Z) → ↥U := fun i ↦
    ⟨(overQ H.C).col (D.I Z i),Finset.mem_union_left _ (Finset.mem_image_of_mem _ (D.inside Z i))⟩
  let b : Fin ν → ↥U := fun j ↦
    ⟨D.w j,Finset.mem_union_right _ (coordinatesAtASeparation_aux_wmem D η j)⟩
  refine ⟨Sum.elim a b,?_⟩
  ext (i|i) (j|j)
  · change D.part Z ((overQ H.C).col (D.I Z j)) i = _
    simp [part,privateBasesAndResiduals_aux_I,Pi.single_apply,Matrix.one_apply]
  · change D.part Z (D.w j) i = _
    simp [part,privateBasesAndResiduals_aux_w]
  · change D.common ((overQ H.C).col (D.I Z j)) i = _
    simp [common,privateBasesAndResiduals_aux_I]
  · change D.common (D.w j) i = _
    simp [common,privateBasesAndResiduals_aux_w,Pi.single_apply,Matrix.one_apply]

private theorem coordinatesAtASeparation_aux_small {ν : ℕ} {D : Coordinates H X ν}
    (small : ν ≤ 2) (η : ℤˣ) (u : Fin ν → Fin H.d → ℚ)
    (ok : ∀ j, u j = 0 ∨ u j ∈ D.T η ∨ -u j ∈ D.T η) :
    (Matrix.of fun i j ↦ D.common (u j) i).det ∈ Set.range SignType.cast := by
  interval_cases ν
  · exact ⟨1,by simp⟩
  · rw [det_fin_one,Matrix.of_apply]
    have h := ok 0
    simp [T,separatorColumns,List.ofFn_succ] at h
    rcases h with h|h|h
    · exact ⟨0,by simp [h,common]⟩
    · exact ⟨1,by simp [h,common,privateBasesAndResiduals_aux_w]⟩
    · rw [neg_eq_iff_eq_neg.mp h]
      exact ⟨SignType.neg,by simp [common,mulVec_neg,privateBasesAndResiduals_aux_w]⟩
  · let v := commonResidualSign_aux_pair D η
    have dir (i) : u i = 0 ∨ u i = D.w 0 ∨ u i = D.w 1 ∨ u i = v ∨
        u i = -D.w 0 ∨ u i = -D.w 1 ∨ u i = -v := by
      have h := ok i
      simp [T,separatorColumns,List.ofFn_succ,Fin.sum_univ_two,neg_eq_iff_eq_neg] at h
      unfold v commonResidualSign_aux_pair
      simp only [neg_add_rev]
      tauto
    have dbl (x y : Fin H.d → ℚ) (hx : x = 0 ∨ x = D.w 0 ∨ x = D.w 1 ∨ x = v)
        (hy : y = 0 ∨ y = D.w 0 ∨ y = D.w 1 ∨ y = v) :
        commonResidualSign_aux_det D x y ∈ Set.range SignType.cast := by
      have h0 : D.common 0 = 0 := map_zero (privateBasesAndResiduals_aux_common D)
      have val := commonResidualSign_aux_diag D η
      have unit : |((η : ℤ) : ℚ)| = 1 := by
        rcases Int.isUnit_iff.mp η.isUnit with e|e <;> simp [e]
      rw [privateBasesAndResiduals_aux_sign]
      rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
        simp [commonResidualSign_aux_det,h0,v,commonResidualSign_aux_coord,val.1,val.2,unit]
    have norm (i) : ∃ x, (x = 0 ∨ x = D.w 0 ∨ x = D.w 1 ∨ x = v) ∧ (u i = x ∨ u i = -x) := by
      rcases dir i with e|e|e|e|e|e|e
      · exact ⟨0,by simp,Or.inl e⟩
      · exact ⟨D.w 0,by simp,Or.inl e⟩
      · exact ⟨D.w 1,by simp,Or.inl e⟩
      · exact ⟨v,by simp,Or.inl e⟩
      · exact ⟨D.w 0,by simp,Or.inr e⟩
      · exact ⟨D.w 1,by simp,Or.inr e⟩
      · exact ⟨v,by simp,Or.inr e⟩
    rw [det_fin_two]
    simp only [Matrix.of_apply]
    rw [mul_comm (D.common (u 1) 0)]
    change commonResidualSign_aux_det D (u 0) (u 1) ∈ _
    obtain ⟨x,hx,ex⟩ := norm 0
    obtain ⟨y,hy,ey⟩ := norm 1
    have h := dbl x y hx hy
    have neg (x y) : commonResidualSign_aux_det D x (-y) = -commonResidualSign_aux_det D x y := by
      simp only [commonResidualSign_aux_det,commonResidualSign_aux_neg,Pi.neg_apply]
      ring
    rcases ex with e|e <;> rcases ey with f|f <;>
      simpa only [e,f,commonResidualSign_aux_detneg,neg,privateBasesAndResiduals_aux_sign,
        abs_neg,neg_eq_zero] using h

theorem coordinatesAtASeparation_aux_full {ι J : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι J ℚ} (unit : UnitColumns M)
    (minors : ∀ f : ι → J, (M.submatrix id f).det ∈ Set.range SignType.cast) :
    M.IsTotallyUnimodular := by
  let e := Fintype.equivFin ι
  obtain ⟨b,hb⟩ := unit
  have ident : (M.submatrix e.symm id).submatrix id (b ∘ e.symm) = 1 := by
    ext i j
    change (M.submatrix id b) (e.symm i) (e.symm j) = _
    rw [hb]; simp [Matrix.one_apply]
  have tu : (M.submatrix e.symm id).IsTotallyUnimodular := by
    apply Shared.Saturation.isTotallyUnimodular_of_identity ident
    intro f
    have h := minors (f ∘ e)
    rw [← det_submatrix_equiv_self e.symm] at h
    simpa [submatrix_submatrix,Function.comp_def] using h
  have h := tu.submatrix e id
  rw [submatrix_submatrix,Equiv.symm_comp_self,Function.id_comp,submatrix_id_id] at h
  exact h

theorem coordinatesAtASeparation_aux_block {p t : ℕ} {E J : Type}
    (A : Matrix (Fin p) E ℚ) (B : Matrix (Fin t) E ℚ) (C : Matrix (Fin t) J ℚ)
    (ha : unitFull A) (ok : ∀ I : Fin p → E, (A.submatrix id I).det ≠ 0 →
      ∀ f : Fin t → E ⊕ J, ((fromCols (residual A B I) C).submatrix id f).det ∈
        Set.range SignType.cast) (f : Fin p ⊕ Fin t → E ⊕ J) :
    ((fromBlocks A 0 B C).submatrix id f).det ∈ Set.range SignType.cast := by
  let e := Equiv.sumEmpty (Fin t) (Fin 0)
  let g := Equiv.sumCongr (Equiv.refl (Fin p)) e
  let C' := C.submatrix e id
  have eq : ((fromBlocks A 0 B C).submatrix id f).submatrix g g =
      (block A B C').submatrix id (f ∘ g) := by
    ext (i|(i|i)) j
    · simp [block]; cases f (g j) <;> rfl
    · simp [block]; cases f (g j) <;> rfl
    exact Fin.elim0 i
  rw [← det_submatrix_equiv_self g,eq,privateBasesAndResiduals_aux_sign]
  by_cases hz : ((block A B C').submatrix id (f ∘ g)).det = 0
  · exact Or.inl hz
  right
  have hm : |((block A B C').submatrix id (f ∘ g)).det| ∈ magnitudes (block A B C') :=
    ⟨abs_ne_zero.mpr hz,_,rfl⟩
  obtain ⟨I,hI,ne,l,hl⟩ := (mem_magnitudes_iff ha B C' _).mp hm
  have he : (remaining A B C' I).submatrix id l =
      ((fromCols (residual A B I) C).submatrix id (l ∘ e.symm)).submatrix e e := by
    ext (i|i) j
    · simp only [submatrix_apply,id_eq,Function.comp_apply,Equiv.symm_apply_apply]
      cases l j <;> rfl
    exact Fin.elim0 i
  rw [he,det_submatrix_equiv_self] at hl
  rw [← hl]
  exact (privateBasesAndResiduals_aux_sign.mp (ok I hI _)).resolve_left
    (fun h ↦ ne (hl.symm.trans (by rw [h,abs_zero])))

private def coordinatesAtASeparation_aux_good (D : Coordinates H X ν) (η : ℤˣ) :=
  ∀ Z, ∀ u ∈ D.residuals Z, u = 0 ∨ u ∈ D.T η ∨ -u ∈ D.T η

private theorem coordinatesAtASeparation_aux_plus
    {b : Block} (K : Configuration b) {X : Finset (Fin K.H.h)} {ν : ℕ}
    (least : LeastSeparation K.H ν X) (D : Coordinates K.H X ν)
    (η : ℤˣ) (ok : coordinatesAtASeparation_aux_good D η) (Z : Side) :
    (D.plus Z η).IsTotallyUnimodular := by
  let A := D.privateMatrix Z
  let W := (overQ K.H.C).col
  let B := Matrix.of fun i (c : Z.labels X) ↦ D.common (W c.val) i
  let C := Matrix.of fun i (c : D.T η) ↦ D.common c.val i
  have dim : finrank ℚ (shared K.H X) = ν := least.2.1.1
  have ha : unitFull A := by
    intro I h
    have tu := (privateBasesAndResiduals K ν X least D).1 Z |>.2
    exact (privateBasesAndResiduals_aux_sign.mp
      ((isTotallyUnimodular_iff _).mp tu _ id I)).resolve_left h
  have checked (I) (hI : (A.submatrix id I).det ≠ 0)
      (f : Fin ν → ↥(Z.labels X) ⊕ ↥(D.T η)) :
      ((fromCols (residual A B I) C).submatrix id f).det ∈ Set.range SignType.cast := by
    have inj : Function.Injective I := by
      intro i j h
      by_contra hn
      exact hI (det_zero_of_column_eq hn (fun r ↦ by simp [h]))
    let P : D.PrivateBasis Z := ⟨⟨I,inj⟩,hI⟩
    let y := Sum.elim P.ρ (Subtype.val : ↥(D.T η) → Fin K.H.d → ℚ)
    have calcρ (c : Z.labels X) : D.common (P.ρ c) = (residual A B I).col c := by
      let θ := P.matrix⁻¹ *ᵥ A.col c
      change privateBasesAndResiduals_aux_common D (W c.val - ∑ i, θ i • W (I i).val) = _
      rw [map_sub,map_sum]
      simp_rw [map_smul]
      change B.col c - _ = B.col c - (B.submatrix id I * P.matrix⁻¹ * A).col c
      rw [col_mul_eq_mulVec_col,← mulVec_mulVec]
      congr 1
      ext i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have eq (s) : D.common (y s) = (fromCols (residual A B I) C).col s := by
      cases s with
      | inl c => exact calcρ c
      | inr c => rfl
    have valid (s) : y s = 0 ∨ y s ∈ D.T η ∨ -y s ∈ D.T η := by
      cases s with
      | inl c => exact ok Z _ ⟨P,c,rfl⟩
      | inr c => exact Or.inr (Or.inl c.property)
    have he : (fromCols (residual A B I) C).submatrix id f =
        Matrix.of fun i j ↦ D.common (y (f j)) i := by
      ext i j
      exact congrFun (eq (f j)).symm i
    rw [he]
    exact coordinatesAtASeparation_aux_small least.1 η _ fun j ↦ valid _
  apply coordinatesAtASeparation_aux_full (coordinatesAtASeparation_aux_units D Z η)
  intro f
  have rep (j) : ∃ s, (D.plus Z η).col (f j) = (fromBlocks A 0 B C).col s := by
    have hf := (f j).property
    rcases Finset.mem_union.mp hf with h|h
    · obtain ⟨c,hc,eq⟩ := Finset.mem_image.mp h
      refine ⟨.inl ⟨c,hc⟩,?_⟩
      ext (i|i)
      · change D.part Z (f j).val i = D.part Z ((overQ K.H.C).col c) i
        rw [eq]
      · change D.common (f j).val i = D.common ((overQ K.H.C).col c) i
        rw [eq]
    · refine ⟨.inr ⟨_,h⟩,?_⟩
      ext (i|i)
      · exact congrFun (privateBasesAndResiduals_aux_zero D dim
          (coordinatesAtASeparation_aux_tmem D η h) Z) i
      · rfl
  choose g hg using rep
  rw [show (D.plus Z η).submatrix id f = (fromBlocks A 0 B C).submatrix id g from
    Matrix.ext fun i j ↦ congrFun (hg j) i]
  exact coordinatesAtASeparation_aux_block A B C ha checked g

private theorem coordinatesAtASeparation_aux_separator
    {b : Block} (K : Configuration b) {X : Finset (Fin K.H.h)} {ν : ℕ}
    (least : LeastSeparation K.H ν X) (D : Coordinates K.H X ν)
    (η : ℤˣ) (ok : coordinatesAtASeparation_aux_good D η) : D.Separator η := by
  refine ⟨fun _ ↦ coordinatesAtASeparation_aux_tmem D η,fun Z ↦
    ⟨coordinatesAtASeparation_aux_plus K least D η ok Z,
      coordinatesAtASeparation_aux_units D Z η⟩,?_⟩
  intro c hc
  have dim : finrank ℚ (shared K.H X) = ν := least.2.1.1
  have hit (Z : Side) (h : c ∈ Z.labels X) : (overQ K.H.C).col c ∈ D.residuals Z := by
    let B := privateBasesAndResiduals_aux_basis D Z
    refine ⟨B,⟨c,h⟩,?_⟩
    rw [privateBasesAndResiduals_aux_rho]
    change (overQ K.H.C).col c - privateBasesAndResiduals_aux_lift B *ᵥ
      B.matrix⁻¹ *ᵥ D.part Z ((overQ K.H.C).col c) = _
    rw [privateBasesAndResiduals_aux_zero D dim hc,mulVec_zero,mulVec_zero,sub_zero]
  have nz : (overQ K.H.C).col c ≠ 0 := by
    intro e
    apply K.H.nonzero c
    ext i
    exact Int.cast_eq_zero.mp (show (K.H.C i c : ℚ) = 0 from congrFun e i)
  by_cases h : c ∈ X
  · exact (ok .X _ (hit .X h)).resolve_left nz
  exact (ok .Y _ (hit .Y (Finset.mem_compl.mpr h))).resolve_left nz

private theorem coordinatesAtASeparation_aux_existsSign {b : Block} (K : Configuration b)
    {X : Finset (Fin K.H.h)} {ν : ℕ} (least : LeastSeparation K.H ν X)
    (D : Coordinates K.H X ν) : ∃ η : ℤˣ, D.Separator η := by
  suffices good : ∃ η, coordinatesAtASeparation_aux_good D η by
    obtain ⟨η,hη⟩ := good
    exact ⟨η,coordinatesAtASeparation_aux_separator K least D η hη⟩
  have small := least.1
  have dim : finrank ℚ (shared K.H X) = ν := least.2.1.1
  interval_cases ν
  · refine ⟨1,?_⟩
    rintro Z _ ⟨B,c,rfl⟩
    have h := privateBasesAndResiduals_aux_in dim B c
    rw [Submodule.finrank_eq_zero.mp dim] at h
    exact Or.inl h
  · refine ⟨1,?_⟩
    rintro Z _ ⟨B,c,rfl⟩
    have h := privateBasesAndResiduals_aux_in dim B c
    have mixed := (privateBasesAndResiduals K 1 X least D).2.1
    have ternary : D.common (B.ρ c) 0 ∈ Set.range SignType.cast := by
      cases Z with
      | X =>
        let P := privateBasesAndResiduals_aux_basis D .Y
        obtain ⟨y,_⟩ := privateBasesAndResiduals_aux_choice dim P
        simpa [det_fin_one] using mixed B P 1 le_rfl (fun _ ↦ c) y
      | Y =>
        let P := privateBasesAndResiduals_aux_basis D .X
        obtain ⟨x,_⟩ := privateBasesAndResiduals_aux_choice dim P
        simpa [det_fin_one] using mixed P B 0 (by decide) x (fun _ ↦ c)
    have eq : B.ρ c = D.common (B.ρ c) 0 • D.w 0 := by
      apply privateBasesAndResiduals_aux_eq D
      · intro Z'
        rw [privateBasesAndResiduals_aux_zero D dim h,privateBasesAndResiduals_aux_zero D dim
          ((shared K.H X).smul_mem _ (D.inShared 0))]
      · change _ = privateBasesAndResiduals_aux_common D (_ • _)
        rw [map_smul]
        ext i
        change _ = D.common (B.ρ c) 0 * D.common (D.w 0) i
        fin_cases i
        simp [common,privateBasesAndResiduals_aux_w]
    obtain ⟨s,hs⟩ := ternary
    rw [eq,← hs]
    cases s <;> simp [coordinatesAtASeparation_aux_wmem]
  · exact commonResidualSign K X least D

end

section

open IP.Greedy

variable {m d h ν : ℕ} {H : Host m} {X : Finset (Fin H.h)}
  (C : Matrix (Fin d) (Fin h) ℚ)

theorem coordinatesAtASeparation_aux_rank (S : Finset (Fin h))
    (li : LinearIndepOn ℚ C.col (S : Set (Fin h))) :
    finrank ℚ (spanOf C S) = S.card := by
  rw [spanOf,finrank_span_set_eq_ncard li.id_image,li.injOn.ncard_image,Set.ncard_coe_finset]

private def coordinatesAtASeparation_aux_grow (S T : Finset (Fin h)) :=
  scan Cᵀ ((List.finRange h).filter fun i ↦ decide (i ∈ T)) S \ S

private theorem coordinatesAtASeparation_aux_grown (S T : Finset (Fin h))
    (li : LinearIndepOn ℚ C.col (S : Set (Fin h))) :
    let I := coordinatesAtASeparation_aux_grow C S T
    I ⊆ T ∧ LinearIndepOn ℚ C.col (I : Set (Fin h)) ∧
      Disjoint (spanOf C I) (spanOf C S) ∧ spanOf C I ⊔ spanOf C S = spanOf C T ⊔ spanOf C S := by
  intro I
  let L := (List.finRange h).filter fun i ↦ decide (i ∈ T)
  have hli : LinearIndepOn ℚ Cᵀ (S : Set (Fin h)) := li
  obtain ⟨sub,cover,ind,all⟩ := scan_spec Cᵀ L hli
  have within : I ⊆ T := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hi
    have h₃ := (Finset.mem_union.mp (cover h₁)).resolve_left h₂
    simpa [L] using h₃
  have union : I ∪ S = scan Cᵀ L S := Finset.sdiff_union_of_subset sub
  have dj : Disjoint (I : Set (Fin h)) (S : Set (Fin h)) :=
    Set.disjoint_left.mpr fun _ hi ↦ (Finset.mem_sdiff.mp hi).2
  have full : LinearIndepOn ℚ C.col ((I : Set (Fin h)) ∪ (S : Set (Fin h))) := by
    rw [← Finset.coe_union,union]
    exact ind
  obtain ⟨i,_,dis⟩ := (linearIndepOn_union_iff dj).mp full
  refine ⟨within,i,dis,le_antisymm (sup_le_sup (span_mono Cᵀ within) le_rfl) ?_⟩
  refine sup_le ?_ le_sup_right
  have hit : spanOf C T ≤ spanOf C (scan Cᵀ L S) :=
    span_le Cᵀ fun j hj ↦ all j (by simp [L,hj])
  rw [← union] at hit
  simpa only [spanOf,Finset.coe_union,Set.image_union,Submodule.span_union] using hit

private def coordinatesAtASeparation_aux_Iset (S : Finset (Fin h)) :=
  coordinatesAtASeparation_aux_grow C (basis Cᵀ Sᶜ) S

private def coordinatesAtASeparation_aux_Jset (S : Finset (Fin h)) :=
  coordinatesAtASeparation_aux_grow C (coordinatesAtASeparation_aux_Iset C S) S

private theorem coordinatesAtASeparation_aux_split (S : Finset (Fin h))
    (dim : finrank ℚ ↥(spanOf C S ⊓ spanOf C Sᶜ) = ν) :
    let I := coordinatesAtASeparation_aux_Iset C S
    let J := coordinatesAtASeparation_aux_Jset C S
    let U := spanOf C S ⊓ spanOf C Sᶜ
    I ⊆ S ∧ J ⊆ S ∧ I.card = rankOf C S - ν ∧ J.card = ν ∧
      (spanOf C S = spanOf C I ⊔ U ∧ Disjoint (spanOf C I) U) ∧
      spanOf C S = spanOf C I ⊔ spanOf C J := by
  intro I J U
  obtain ⟨_,ind,he⟩ := basis_spec Cᵀ Sᶜ
  change spanOf C (basis Cᵀ Sᶜ) = spanOf C Sᶜ at he
  obtain ⟨sub,hi,dj,eq⟩ := coordinatesAtASeparation_aux_grown C (basis Cᵀ Sᶜ) S ind
  rw [he] at dj eq
  have incl : spanOf C I ≤ spanOf C S := span_mono Cᵀ sub
  change spanOf C I ⊔ spanOf C Sᶜ = _ at eq
  have parts : spanOf C S = spanOf C I ⊔ U := by
    change spanOf C S = spanOf C I ⊔ (spanOf C S ⊓ spanOf C Sᶜ)
    rw [inf_comm,← sup_inf_assoc_of_le _ incl,eq,inf_eq_right.mpr le_sup_left]
  have dis : Disjoint (spanOf C I) U := dj.mono_right inf_le_right
  have ri := coordinatesAtASeparation_aux_rank C I hi
  have count : I.card + ν = rankOf C S := by
    have hx := Submodule.finrank_sup_add_finrank_inf_eq (spanOf C I) U
    rw [← parts,dis.eq_bot,finrank_bot,add_zero,ri,show finrank ℚ U = ν from dim] at hx
    exact hx.symm
  obtain ⟨sj,hj,dj',eq'⟩ := coordinatesAtASeparation_aux_grown C I S hi
  have rest : spanOf C J ⊔ spanOf C I = spanOf C S := eq'.trans (sup_eq_left.mpr incl)
  refine ⟨sub,sj,by omega,?_,⟨parts,dis⟩,rest.symm.trans (sup_comm ..)⟩
  have hx := Submodule.finrank_sup_add_finrank_inf_eq (spanOf C J) (spanOf C I)
  change Disjoint (spanOf C J) (spanOf C I) at dj'
  rw [rest,dj'.eq_bot,finrank_bot,add_zero,coordinatesAtASeparation_aux_rank C J hj,ri] at hx
  unfold rankOf at count
  omega

end

section

variable {m ν : ℕ} {H : Host m} {X : Finset (Fin H.h)}

theorem coordinatesAtASeparation_aux_top (H : Host m) (X : Finset (Fin H.h)) :
    spanOf (overQ H.C) X ⊔ spanOf (overQ H.C) Xᶜ = ⊤ := by
  obtain ⟨j,hj⟩ := H.units
  have iden : (overQ H.C).submatrix id j = 1 := by
    change overQ (H.C.submatrix id j) = _
    rw [hj,overQ,Matrix.map_one _ (map_zero _) (map_one _)]
  have top : Submodule.span ℚ (Set.range ((overQ H.C).submatrix id j).col) = ⊤ := by
    rw [iden,← range_mulVecLin,show (1 : Matrix (Fin H.d) (Fin H.d) ℚ).mulVecLin =
      LinearMap.id by ext; simp,LinearMap.range_id]
  apply top_unique
  rw [← top]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  by_cases hi : j i ∈ X
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨j i,hi,rfl⟩)
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨j i,Finset.mem_compl.mpr hi,rfl⟩)

theorem coordinatesAtASeparation_aux_sum (dim : finrank ℚ (shared H X) = ν) :
    privateSize H X ν .X + privateSize H X ν .Y + ν = H.d := by
  have hx : ν ≤ rankOf (overQ H.C) X := dim ▸ Submodule.finrank_mono inf_le_left
  have hy : ν ≤ rankOf (overQ H.C) Xᶜ := dim ▸ Submodule.finrank_mono inf_le_right
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (spanOf (overQ H.C) X) (spanOf (overQ H.C) Xᶜ)
  unfold shared at dim
  rw [coordinatesAtASeparation_aux_top,finrank_top,finrank_pi,Fintype.card_fin,dim] at h
  change H.d + ν = rankOf (overQ H.C) X + rankOf (overQ H.C) Xᶜ at h
  change rankOf (overQ H.C) X - ν + (rankOf (overQ H.C) Xᶜ - ν) + ν = H.d
  omega

private def coordinatesAtASeparation_aux_order (dim : finrank ℚ (shared H X) = ν) :
    privateBasesAndResiduals_aux_rows H X ν ⊕ Fin ν ≃ Fin H.d :=
  ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv).trans
    (finCongr (coordinatesAtASeparation_aux_sum dim))

private def coordinatesAtASeparation_aux_pos (dim : finrank ℚ (shared H X) = ν) :
    Parts H X ν ≃ Fin H.d :=
  Equiv.trans (Equiv.sumCongr
    (show (Σ Z, Fin (privateSize H X ν Z)) ≃ privateBasesAndResiduals_aux_rows H X ν from
      { toFun := fun ⟨Z,i⟩ ↦ match Z with
          | .X => .inl i
          | .Y => .inr i
        invFun := Sum.elim (fun i ↦ ⟨Side.X,i⟩) (fun i ↦ ⟨Side.Y,i⟩)
        left_inv := by rintro ⟨_|_,i⟩ <;> rfl
        right_inv := by rintro (_|_) <;> rfl }) (Equiv.refl _))
    (coordinatesAtASeparation_aux_order dim)

private theorem coordinatesAtASeparation_aux_side (dim : finrank ℚ (shared H X) = ν)
    (Z : Side) :
    let S := Z.labels X
    let I := coordinatesAtASeparation_aux_Iset (overQ H.C) S
    let J := coordinatesAtASeparation_aux_Jset (overQ H.C) S
    I ⊆ S ∧ J ⊆ S ∧ I.card = privateSize H X ν Z ∧ J.card = ν ∧
      (spanOf (overQ H.C) S = spanOf (overQ H.C) I ⊔ shared H X ∧
        Disjoint (spanOf (overQ H.C) I) (shared H X)) ∧
      spanOf (overQ H.C) S = spanOf (overQ H.C) I ⊔ spanOf (overQ H.C) J := by
  cases Z with
  | X => exact coordinatesAtASeparation_aux_split (overQ H.C) X dim
  | Y =>
    have d : finrank ℚ ↥(spanOf (overQ H.C) Xᶜ ⊓ spanOf (overQ H.C) Xᶜᶜ) = ν := by
      rw [compl_compl,inf_comm]
      exact dim
    have t := coordinatesAtASeparation_aux_split (overQ H.C) Xᶜ d
    simp only [compl_compl,inf_comm (spanOf (overQ H.C) Xᶜ)] at t
    exact t

variable (dim : finrank ℚ (shared H X) = ν)

private def coordinatesAtASeparation_aux_I (dim : finrank ℚ (shared H X) = ν) (Z : Side) :
    Fin (privateSize H X ν Z) ↪ Fin H.h :=
  ((coordinatesAtASeparation_aux_Iset (overQ H.C) (Z.labels X)).orderEmbOfFin
    (coordinatesAtASeparation_aux_side dim Z).2.2.1).toEmbedding

private def coordinatesAtASeparation_aux_J (dim : finrank ℚ (shared H X) = ν) (Z : Side) :
    Fin ν ↪ Fin H.h :=
  ((coordinatesAtASeparation_aux_Jset (overQ H.C) (Z.labels X)).orderEmbOfFin
    (coordinatesAtASeparation_aux_side dim Z).2.2.2.1).toEmbedding

private theorem coordinatesAtASeparation_aux_spans (dim : finrank ℚ (shared H X) = ν) (Z : Side) :
    let S := spanOf (overQ H.C) (Z.labels X)
    let V := Submodule.span ℚ (Set.range ((overQ H.C).col ∘ coordinatesAtASeparation_aux_I dim Z))
    let W := Submodule.span ℚ (Set.range ((overQ H.C).col ∘ coordinatesAtASeparation_aux_J dim Z))
    (S = V ⊔ shared H X ∧ Disjoint V (shared H X)) ∧ S = V ⊔ W := by
  have ri : Set.range (coordinatesAtASeparation_aux_I dim Z) =
      ↑(coordinatesAtASeparation_aux_Iset (overQ H.C) (Z.labels X)) :=
    Finset.range_orderEmbOfFin _ _
  have rj : Set.range (coordinatesAtASeparation_aux_J dim Z) =
      ↑(coordinatesAtASeparation_aux_Jset (overQ H.C) (Z.labels X)) :=
    Finset.range_orderEmbOfFin _ _
  simp only [Set.range_comp,ri,rj]
  exact (coordinatesAtASeparation_aux_side dim Z).2.2.2.2

end

section

variable {m ν : ℕ} {H : Host m} {X : Finset (Fin H.h)}

private def coordinatesAtASeparation_aux_labels (dim : finrank ℚ (shared H X) = ν) (Z : Side) :
    Fin H.d → Fin H.h :=
  Sum.elim (Sum.elim (coordinatesAtASeparation_aux_I dim .X)
    (coordinatesAtASeparation_aux_I dim .Y)) (coordinatesAtASeparation_aux_J dim Z) ∘
      (coordinatesAtASeparation_aux_order dim).symm

private theorem coordinatesAtASeparation_aux_unit (dim : finrank ℚ (shared H X) = ν)
    (Z : Side) :
    IsUnit (H.C.submatrix id (coordinatesAtASeparation_aux_labels dim Z)).det := by
  let e := coordinatesAtASeparation_aux_order dim
  let I := coordinatesAtASeparation_aux_I dim
  let J := coordinatesAtASeparation_aux_J dim
  let g := coordinatesAtASeparation_aux_labels dim Z
  let C := overQ H.C
  let V := Submodule.span ℚ (Set.range (C.submatrix id g).col)
  have priv (S : Side) : Submodule.span ℚ (Set.range (C.col ∘ I S)) ≤ V := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    cases S with
    | X =>
      refine ⟨e (.inl (.inl i)),?_⟩
      change C.col (g _) = C.col (I .X i)
      simp [g,I,e,coordinatesAtASeparation_aux_labels]
    | Y =>
      refine ⟨e (.inl (.inr i)),?_⟩
      change C.col (g _) = C.col (I .Y i)
      simp [g,I,e,coordinatesAtASeparation_aux_labels]
  have last : Submodule.span ℚ (Set.range (C.col ∘ J Z)) ≤ V := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    refine ⟨e (.inr i),?_⟩
    change C.col (g _) = C.col (J Z i)
    simp [g,J,e,coordinatesAtASeparation_aux_labels]
  have main : spanOf C (Z.labels X) ≤ V := by
    rw [(coordinatesAtASeparation_aux_spans dim Z).2]
    exact sup_le (priv Z) last
  have both (S : Side) : spanOf C (S.labels X) ≤ V := by
    rw [(coordinatesAtASeparation_aux_spans dim S).1.1]
    refine sup_le (priv S) (le_trans ?_ main)
    cases Z
    · exact inf_le_left
    · exact inf_le_right
  have full : V = ⊤ := top_unique (by
    rw [← coordinatesAtASeparation_aux_top H X]
    exact sup_le (both .X) (both .Y))
  have li : LinearIndependent ℚ (C.submatrix id g).col := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    change Fintype.card (Fin H.d) = finrank ℚ V
    rw [full,finrank_top,finrank_pi]
  have rows : LinearIndependent ℚ C.row := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    change Fintype.card (Fin H.d) = finrank ℚ (Submodule.span ℚ (Set.range C.row))
    rw [← rank_eq_finrank_span_row,rank_eq_finrank_span_cols,
      show Submodule.span ℚ (Set.range C.col) = ⊤ by
        apply top_unique
        rw [← full]
        exact Submodule.span_mono (Set.range_comp_subset_range g C.col),
      finrank_top,finrank_pi]
  have hb : ColumnBasis H.C g := (propertiesOfTUMatrices_aux_basis g).mp
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (linearIndependent_col_iff_isUnit.mp li)))
  exact ((propertiesOfTUMatrices H.C).2.1 H.tu rows).1 g hb |>.1

end

section

variable {m ν : ℕ} {H : Host m} {X : Finset (Fin H.h)}

private def coordinatesAtASeparation_aux_W (dim : finrank ℚ (shared H X) = ν) :=
  let I := coordinatesAtASeparation_aux_I dim
  let J := coordinatesAtASeparation_aux_J dim
  let e := coordinatesAtASeparation_aux_order dim
  let M := H.C.submatrix id (coordinatesAtASeparation_aux_labels dim .Y)
  let N := H.C.submatrix id (J .X)
  N - H.C.submatrix id (I .X) *
    ((M⁻¹ * N).submatrix (fun i ↦ e (.inl (.inl i))) id)

private theorem coordinatesAtASeparation_aux_Wq (dim : finrank ℚ (shared H X) = ν) :
    let I := coordinatesAtASeparation_aux_I dim
    let J := coordinatesAtASeparation_aux_J dim
    let e := coordinatesAtASeparation_aux_order dim
    let M := (overQ H.C).submatrix id (coordinatesAtASeparation_aux_labels dim .Y)
    let N := (overQ H.C).submatrix id (J .X)
    overQ (coordinatesAtASeparation_aux_W dim) = N - (overQ H.C).submatrix id (I .X) *
      ((M⁻¹ * N).submatrix (fun i ↦ e (.inl (.inl i))) id) := by
  let M := H.C.submatrix id (coordinatesAtASeparation_aux_labels dim .Y)
  let N := H.C.submatrix id (coordinatesAtASeparation_aux_J dim .X)
  have h : (overQ M)⁻¹ * overQ N = overQ (M⁻¹ * N) := by
    rw [privateBasesAndResiduals_aux_inv M (coordinatesAtASeparation_aux_unit dim .Y)]
    exact Matrix.map_mul.symm
  dsimp only
  rw [show ((overQ H.C).submatrix id (coordinatesAtASeparation_aux_labels dim .Y))⁻¹ *
        (overQ H.C).submatrix id (coordinatesAtASeparation_aux_J dim .X) = _ from h]
  unfold coordinatesAtASeparation_aux_W overQ
  rw [Matrix.map_sub _ (map_sub _),Matrix.map_mul]
  rfl

private theorem coordinatesAtASeparation_aux_gap (dim : finrank ℚ (shared H X) = ν) (j : Fin ν) :
    (overQ H.C).col (coordinatesAtASeparation_aux_J dim .X j) -
      (overQ (coordinatesAtASeparation_aux_W dim)).col j ∈
        Submodule.span ℚ (Set.range ((overQ H.C).col ∘ coordinatesAtASeparation_aux_I dim .X)) := by
  rw [coordinatesAtASeparation_aux_Wq]
  let I := coordinatesAtASeparation_aux_I dim
  let J := coordinatesAtASeparation_aux_J dim
  let e := coordinatesAtASeparation_aux_order dim
  let C := overQ H.C
  let M := C.submatrix id (coordinatesAtASeparation_aux_labels dim .Y)
  let N := C.submatrix id (J .X)
  let A := C.submatrix id (I .X)
  let T := (M⁻¹ * N).submatrix (fun i ↦ e (.inl (.inl i))) id
  change N.col j - (N.col j - (A * T).col j) ∈ Submodule.span ℚ (Set.range A.col)
  rw [sub_sub_cancel,← range_mulVecLin,col_mul_eq_mulVec_col]
  exact ⟨_,rfl⟩

private theorem coordinatesAtASeparation_aux_inside (dim : finrank ℚ (shared H X) = ν)
    (Z : Side) (i) : coordinatesAtASeparation_aux_I dim Z i ∈ Z.labels X :=
  (coordinatesAtASeparation_aux_side dim Z).1 (Finset.orderEmbOfFin_mem _ _ _)

private theorem coordinatesAtASeparation_aux_insideJ (dim : finrank ℚ (shared H X) = ν)
    (Z : Side) (i) : coordinatesAtASeparation_aux_J dim Z i ∈ Z.labels X :=
  (coordinatesAtASeparation_aux_side dim Z).2.1 (Finset.orderEmbOfFin_mem _ _ _)

theorem coordinatesAtASeparation_aux_expand {ι : Type} [Fintype ι] {d : ℕ}
    (A : Matrix (Fin d) ι ℚ) (x : ι → ℚ) : A *ᵥ x = ∑ i, x i • A.col i := by
  ext i
  simp only [mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem coordinatesAtASeparation_aux_in (dim : finrank ℚ (shared H X) = ν) (j : Fin ν) :
    (overQ (coordinatesAtASeparation_aux_W dim)).col j ∈ shared H X := by
  let I := coordinatesAtASeparation_aux_I dim
  let J := coordinatesAtASeparation_aux_J dim
  let e := coordinatesAtASeparation_aux_order dim
  let C := overQ H.C
  let g := coordinatesAtASeparation_aux_labels dim .Y
  let M := C.submatrix id g
  let N := C.submatrix id (J .X)
  let A := C.submatrix id (I .X)
  let T := (M⁻¹ * N).submatrix (fun i ↦ e (.inl (.inl i))) id
  have h : N.col j ∈ spanOf C X :=
    Submodule.subset_span ⟨_,coordinatesAtASeparation_aux_insideJ dim .X j,rfl⟩
  constructor
  · have incl : Submodule.span ℚ (Set.range (C.col ∘ I .X)) ≤ spanOf C X :=
      le_sup_left.trans (coordinatesAtASeparation_aux_spans dim .X).1.1.ge
    exact (spanOf C X).sub_mem_iff_right h |>.mp (incl (coordinatesAtASeparation_aux_gap dim j))
  rw [coordinatesAtASeparation_aux_Wq]
  change N.col j - (A * T).col j ∈ spanOf C Xᶜ
  have hu : IsUnit M.det := by
    change IsUnit (overQ (H.C.submatrix id g)).det
    rw [propertiesOfTUMatrices_aux_det]
    exact (coordinatesAtASeparation_aux_unit dim .Y).map (Int.castRingHom ℚ)
  let v := (M⁻¹ * N).col j
  have expr : N.col j = ∑ i, v (e i) • M.col (e i) := by
    rw [Equiv.sum_comp e (fun k ↦ v k • M.col k)]
    have eq : M *ᵥ v = N.col j := by
      rw [show v = (M⁻¹ * N).col j from rfl,← col_mul_eq_mulVec_col,← Matrix.mul_assoc,
        mul_nonsing_inv _ hu,Matrix.one_mul]
    exact eq.symm.trans (coordinatesAtASeparation_aux_expand _ _)
  have first : (A * T).col j = ∑ i, v (e (.inl (.inl i))) • M.col (e (.inl (.inl i))) := by
    rw [col_mul_eq_mulVec_col,coordinatesAtASeparation_aux_expand]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change v _ • C.col (I .X i) = v _ • C.col (g _)
    simp [g,I,e,coordinatesAtASeparation_aux_labels]
  rw [expr,Fintype.sum_sum_type,Fintype.sum_sum_type,first,add_assoc,add_sub_cancel_left]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_)
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_)
  · change C.col (g _) ∈ _
    simp only [g,e,coordinatesAtASeparation_aux_labels,Function.comp_apply,
      Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    exact Submodule.subset_span ⟨_,coordinatesAtASeparation_aux_inside dim .Y i,rfl⟩
  · change C.col (g _) ∈ _
    simp only [g,e,coordinatesAtASeparation_aux_labels,Function.comp_apply,
      Equiv.symm_apply_apply,Sum.elim_inr]
    exact Submodule.subset_span ⟨_,coordinatesAtASeparation_aux_insideJ dim .Y i,rfl⟩

private def coordinatesAtASeparation_aux_Q (dim : finrank ℚ (shared H X) = ν) :=
  let I := coordinatesAtASeparation_aux_I dim
  let P := H.C.submatrix id (Sum.elim (I .X) (I .Y))
  (fromCols P (coordinatesAtASeparation_aux_W dim)).submatrix id
    (coordinatesAtASeparation_aux_order dim).symm

private theorem coordinatesAtASeparation_aux_det (dim : finrank ℚ (shared H X) = ν) :
    IsUnit (coordinatesAtASeparation_aux_Q dim).det := by
  let I := coordinatesAtASeparation_aux_I dim
  let J := coordinatesAtASeparation_aux_J dim
  let e := coordinatesAtASeparation_aux_order dim
  let g := coordinatesAtASeparation_aux_labels dim .X
  let P := (overQ H.C).submatrix id (Sum.elim (I .X) (I .Y))
  let N := (overQ H.C).submatrix id (J .X)
  let W := overQ (coordinatesAtASeparation_aux_W dim)
  let Q := coordinatesAtASeparation_aux_Q dim
  have gap (j) : ∃ θ, N.col j - W.col j = P *ᵥ θ := by
    have le : Submodule.span ℚ (Set.range ((overQ H.C).col ∘ I .X)) ≤ LinearMap.range P.mulVecLin := by
      rw [range_mulVecLin]
      apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨.inl i,rfl⟩
    obtain ⟨θ,h⟩ := le (coordinatesAtASeparation_aux_gap dim j)
    exact ⟨θ,h.symm⟩
  have eq : (H.C.submatrix id g).det = Q.det := by
    apply (Int.cast_injective (α := ℚ))
    rw [← propertiesOfTUMatrices_aux_det,← propertiesOfTUMatrices_aux_det,
      ← det_submatrix_equiv_self e,← det_submatrix_equiv_self e (overQ Q)]
    have he : (overQ (H.C.submatrix id g)).submatrix e e =
        (fromCols P N).submatrix e id := by
      ext i (j|j)
      · change overQ H.C (e i) (g (e (.inl j))) = _
        simp [g,e,coordinatesAtASeparation_aux_labels,P,I]
      · change overQ H.C (e i) (g (e (.inr j))) = _
        simp [g,e,coordinatesAtASeparation_aux_labels,N,J]
    have hq : (overQ Q).submatrix e e = (fromCols P W).submatrix e id := by
      ext i j
      change ((fromCols (H.C.submatrix id (Sum.elim (I .X) (I .Y))) (coordinatesAtASeparation_aux_W dim) (e i) (e.symm (e j)) : ℤ) : ℚ) = _
      rw [Equiv.symm_apply_apply]
      cases j <;> rfl
    rw [he,hq,privateBasesAndResiduals_aux_det_clear e P N W gap]
  change IsUnit Q.det
  rw [← eq]
  exact coordinatesAtASeparation_aux_unit dim .X

def coordinatesAtASeparation_aux_coordinates (dim : finrank ℚ (shared H X) = ν) :
    Coordinates H X ν where
  I := coordinatesAtASeparation_aux_I dim
  inside := coordinatesAtASeparation_aux_inside dim
  J := coordinatesAtASeparation_aux_J dim .X
  inX := coordinatesAtASeparation_aux_insideJ dim .X
  w := (overQ (coordinatesAtASeparation_aux_W dim)).col
  inShared := coordinatesAtASeparation_aux_in dim
  Q := coordinatesAtASeparation_aux_Q dim
  det := coordinatesAtASeparation_aux_det dim
  pos := coordinatesAtASeparation_aux_pos dim
  privateCols := by
    intro Z i
    cases Z <;> ext k <;> simp [coordinatesAtASeparation_aux_Q,coordinatesAtASeparation_aux_pos,Matrix.col]
  sharedCols := by
    intro j
    ext k
    simp [coordinatesAtASeparation_aux_Q,coordinatesAtASeparation_aux_pos,overQ,Matrix.col]
  splits := fun Z ↦ (coordinatesAtASeparation_aux_spans dim Z).1
  residual := coordinatesAtASeparation_aux_gap dim

end

section

open findingSeparation_aux_search Coordinates

variable {m ν : ℕ} {H : Host m} {X : Finset (Fin H.h)}

private def coordinatesAtASeparation_aux_rows (D : Coordinates H X ν) :=
  Fin.append (fun i ↦ D.pos (.inl ⟨Side.X,i⟩)) (fun j ↦ D.pos (.inr j))

private def coordinatesAtASeparation_aux_trial (D : Coordinates H X ν) (η : ℤˣ) :=
  let old := (D.Q⁻¹ * H.C).submatrix (coordinatesAtASeparation_aux_rows D) (X.orderEmbOfFin rfl)
  let fresh : Matrix (Fin (privateSize H X ν .X + ν)) (Fin 1) ℤ :=
    Matrix.of fun i _ ↦ Fin.append (fun _ : Fin (privateSize H X ν .X) ↦ (0 : ℤ))
      (fun j : Fin ν ↦ if j.val = 0 then 1 else (η : ℤ)) i
  findingSeparation_aux_search.append old fresh

/-- The two trials differ only in the sign of the last common coordinate. A TU trial
minimizes the sum of squared minors. Claim 2 rules out a tie at order two by giving
a residual whose determinant with the opposite trial has magnitude two. -/
def coordinatesAtASeparation_aux_sign (D : Coordinates H X ν) : ℤˣ :=
  if mass (coordinatesAtASeparation_aux_trial D 1) ≤
    mass (coordinatesAtASeparation_aux_trial D (-1)) then 1 else -1

theorem coordinatesAtASeparation_aux_castTU {r n : ℕ} (M : Matrix (Fin r) (Fin n) ℤ) :
    TU M ↔ (overQ M).IsTotallyUnimodular := by
  constructor
  · intro h k f g hf hg
    obtain ⟨s,hs⟩ := h k f g hf hg
    change (overQ (M.submatrix f g)).det ∈ _
    rw [propertiesOfTUMatrices_aux_det,← hs]
    exact ⟨s,by cases s <;> simp⟩
  intro h k f g hf hg
  obtain ⟨s,hs⟩ := h k f g hf hg
  change _ = (overQ (M.submatrix f g)).det at hs
  rw [propertiesOfTUMatrices_aux_det] at hs
  refine ⟨s,Int.cast_injective (α := ℚ) ?_⟩
  rw [← hs]
  cases s <;> simp

private theorem coordinatesAtASeparation_aux_pickTU (D : Coordinates H X ν)
    (η : ℤˣ) (htu : TU (coordinatesAtASeparation_aux_trial D η)) :
    TU (coordinatesAtASeparation_aux_trial D (coordinatesAtASeparation_aux_sign D)) := by
  apply representingSeparation_aux_min_tu htu
  · ext i j
    generalize coordinatesAtASeparation_aux_sign D = δ
    induction j using Fin.addCases with
    | left j =>
      change ((coordinatesAtASeparation_aux_trial D η i _ : ℤ) : ZMod 2) =
        ((coordinatesAtASeparation_aux_trial D δ i _ : ℤ) : ZMod 2)
      simp [coordinatesAtASeparation_aux_trial,findingSeparation_aux_search.append]
    | right j =>
      change ((coordinatesAtASeparation_aux_trial D η i _ : ℤ) : ZMod 2) =
        ((coordinatesAtASeparation_aux_trial D δ i _ : ℤ) : ZMod 2)
      induction i using Fin.addCases <;>
        simp [coordinatesAtASeparation_aux_trial,findingSeparation_aux_search.append]
      have h (u : ℤˣ) : ((u : ℤ) : ZMod 2) = 1 := by
        rcases Int.isUnit_iff.mp u.isUnit with h|h <;> rw [h] <;> decide
      split <;> simp [h]
  · have h : η = 1 ∨ η = -1 := by
      rcases Int.isUnit_iff.mp η.isUnit with h|h <;>
        first | exact Or.inl (Units.ext h) | exact Or.inr (Units.ext h)
    unfold coordinatesAtASeparation_aux_sign
    split <;> rcases h with rfl|rfl <;> first | exact le_rfl | assumption | exact le_of_not_ge ‹_›

variable (D : Coordinates H X 2)

private def coordinatesAtASeparation_aux_raw (η : ℤˣ) :=
  let U := Sum.elim (fun c : ↥X ↦ (overQ H.C).col c.val)
    (fun _ : Fin 1 ↦ commonResidualSign_aux_pair D η)
  Matrix.of fun i j ↦ D.onSide .X (U j) i

private theorem coordinatesAtASeparation_aux_rawTU (η : ℤˣ) :
    TU (coordinatesAtASeparation_aux_trial D η) ↔
    (coordinatesAtASeparation_aux_raw D η).IsTotallyUnimodular := by
  let e : Fin (privateSize H X 2 .X) ⊕ Fin 2 ≃ Fin (privateSize H X 2 .X + 2) := finSumFinEquiv
  let f : ↥X ⊕ Fin 1 ≃ Fin (X.card + 1) :=
    (Equiv.sumCongr (X.orderIsoOfFin rfl).toEquiv.symm (Equiv.refl _)).trans finSumFinEquiv
  have eq : (overQ (coordinatesAtASeparation_aux_trial D η)).submatrix e f =
      coordinatesAtASeparation_aux_raw D η := by
    have h : overQ (D.Q⁻¹ * H.C) = (overQ D.Q)⁻¹ * overQ H.C := by
      rw [privateBasesAndResiduals_aux_inv _ D.det]
      exact Matrix.map_mul
    have ev (i c) : ((D.Q⁻¹ * H.C) i c : ℚ) = ((overQ D.Q)⁻¹ *ᵥ (overQ H.C).col c) i := by
      rw [← col_mul_eq_mulVec_col,← h]
      rfl
    have ep : D.part .X (commonResidualSign_aux_pair D η) = 0 := by
      ext i
      simp [part,commonResidualSign_aux_pair,mulVec_add,mulVec_smul,privateBasesAndResiduals_aux_w]
    have ind (c : X) : X.orderEmbOfFin rfl ((X.orderIsoOfFin rfl).symm c) = c.val :=
      congrArg Subtype.val ((X.orderIsoOfFin rfl).apply_symm_apply c)
    ext (i|i) (j|j) <;>
      simp [coordinatesAtASeparation_aux_trial,overQ,coordinatesAtASeparation_aux_raw,
        findingSeparation_aux_search.append,e,f,coordinatesAtASeparation_aux_rows,
        onSide,ep,ev,ind]
    all_goals try rfl
    fin_cases i <;> simp [commonResidualSign_aux_diag]
  rw [coordinatesAtASeparation_aux_castTU,← eq]
  refine ⟨fun h ↦ h.submatrix _ _,fun h ↦ ?_⟩
  simpa only [submatrix_submatrix,Equiv.self_comp_symm,submatrix_id_id] using
    h.submatrix e.symm f.symm

private theorem coordinatesAtASeparation_aux_possible (η : ℤˣ) (ok : D.Separator η) :
    TU (coordinatesAtASeparation_aux_trial D η) := by
  rw [coordinatesAtASeparation_aux_rawTU]
  have mem : commonResidualSign_aux_pair D η ∈ D.T η := by
    simp [T,separatorColumns,List.ofFn_succ,Fin.sum_univ_two,commonResidualSign_aux_pair]
  let U := X.image (overQ H.C).col ∪ D.T η
  let f : ↥X ⊕ Fin 1 → U := Sum.elim (fun c ↦
    ⟨_,Finset.mem_union_left _ (Finset.mem_image_of_mem _ c.property)⟩)
    (fun _ ↦ ⟨_,Finset.mem_union_right _ mem⟩)
  have e : coordinatesAtASeparation_aux_raw D η = (D.plus .X η).submatrix id f := by
    ext i (j|j) <;> rfl
  rw [e]
  exact (ok.2.1 .X).1.submatrix _ _

set_option maxHeartbeats 800000 in
private theorem coordinatesAtASeparation_aux_impossible
    (η : ℤˣ) (ok : TU (coordinatesAtASeparation_aux_trial D η))
    (B : D.PrivateBasis .X) (c : ↥X) (unit : |B.matrix.det| = 1) :
    |commonResidualSign_aux_det D (B.ρ c) (commonResidualSign_aux_pair D η)| ≤ 1 := by
  have tu := (coordinatesAtASeparation_aux_rawTU D η).mp ok
  let p := privateSize H X 2 .X
  let v := commonResidualSign_aux_pair D η
  let W := (overQ H.C).col
  let g : Fin p ⊕ Fin 2 → ↥X ⊕ Fin 1 := Sum.elim (fun i ↦ .inl (B.B i))
    (fun j ↦ if j = 0 then .inl c else .inr 0)
  let L : Matrix (Fin p) (Fin 2) ℚ := Matrix.of fun i j ↦ if j = 0 then D.part .X (W c.val) i else 0
  let R := Matrix.of fun i j ↦ D.common (W (B.B j).val) i
  let S : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
    if j = 0 then D.common (W c.val) i else D.common v i
  have ep : D.part .X v = 0 := by
    ext i
    simp [part,v,commonResidualSign_aux_pair,mulVec_add,mulVec_smul,privateBasesAndResiduals_aux_w]
  have block : (coordinatesAtASeparation_aux_raw D η).submatrix id g =
      fromBlocks B.matrix L R S := by
    ext (i|i) (j|j)
    · rfl
    · fin_cases j <;> simp [coordinatesAtASeparation_aux_raw,g,L,onSide,← show v = commonResidualSign_aux_pair D η from rfl,ep,W]
    · rfl
    · fin_cases j <;> simp [coordinatesAtASeparation_aux_raw,g,S,onSide,v,W]
  have h := (isTotallyUnimodular_iff_fintype _).mp tu (Fin p ⊕ Fin 2) id g
  let _ := B.matrix.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr B.nonsingular)
  rw [block,det_fromBlocks₁₁,invOf_eq_nonsing_inv] at h
  have mag : |B.matrix.det * (S - R * B.matrix⁻¹ * L).det| ≤ 1 := by
    rcases privateBasesAndResiduals_aux_sign.mp h with h|h <;> rw [h]; norm_num
  rw [abs_mul,unit,one_mul] at mag
  have e₀ : (S - R * B.matrix⁻¹ * L).col 0 = D.common (B.ρ c) := by
    let θ := B.matrix⁻¹ *ᵥ (D.privateMatrix .X).col c
    change S.col 0 - (R * B.matrix⁻¹ * L).col 0 =
      privateBasesAndResiduals_aux_common D (W c.val - ∑ i, θ i • W (B.B i).val)
    rw [map_sub,map_sum,col_mul_eq_mulVec_col,← mulVec_mulVec,coordinatesAtASeparation_aux_expand]
    simp_rw [map_smul]
    rfl
  have e₁ : (S - R * B.matrix⁻¹ * L).col 1 = D.common v := by
    change S.col 1 - (R * B.matrix⁻¹ * L).col 1 = _
    rw [col_mul_eq_mulVec_col,show L.col 1 = 0 by ext; simp [L,Matrix.col],mulVec_zero,sub_zero]
    rfl
  rw [det_fin_two] at mag
  have eq (A : Matrix (Fin 2) (Fin 2) ℚ) (i j : Fin 2) : A i j = A.col j i := rfl
  simp only [eq _ _ 0,eq _ _ 1,e₀,e₁] at mag
  simpa only [commonResidualSign_aux_det,mul_comm (D.common v 0),v] using mag

theorem coordinatesAtASeparation_aux_correct {b : Block} (K : Configuration b)
    {X : Finset (Fin K.H.h)} {ν : ℕ} (least : LeastSeparation K.H ν X)
    (D : Coordinates K.H X ν) : D.Separator (coordinatesAtASeparation_aux_sign D) := by
  obtain ⟨η,hη⟩ := coordinatesAtASeparation_aux_existsSign K least D
  by_cases h : ν = 2
  · subst ν
    have tu := coordinatesAtASeparation_aux_possible D η hη
    have selected := coordinatesAtASeparation_aux_pickTU D η tu
    suffices eq : coordinatesAtASeparation_aux_sign D = η by rwa [eq]
    obtain ⟨u,hu,_,n₀,n₁⟩ := commonResidualSign_aux_outside
      (threeResidualDirections K X least D .X) (D.w 0) (D.w 1)
    have claims := privateBasesAndResiduals K 2 X least D
    have integ (i) : ∃ z : ℤ, D.common u i = (z : ℚ) := by
      obtain ⟨B,c,rfl⟩ := hu
      obtain ⟨z,hz⟩ := claims.2.2.1 .X B c
      exact ⟨z (D.pos (.inr i)),congrFun hz _⟩
    obtain ⟨δ,bad⟩ := commonResidualSign_aux_pick D n₀ n₁
      (commonResidualSign_aux_expand D least.2.1.1 hu) integ
    obtain ⟨B,c,rfl⟩ := hu
    have fail : ¬ TU (coordinatesAtASeparation_aux_trial D (-δ)) := fun ok ↦
      bad.not_ge (coordinatesAtASeparation_aux_impossible D _ ok B c
        ((abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mpr ((claims.1 _).1 B)))
    have forced (σ : ℤˣ) (good : TU (coordinatesAtASeparation_aux_trial D σ)) : σ = δ := by
      have ne : σ ≠ -δ := fun e ↦ fail (e ▸ good)
      apply Units.ext
      have neq : (σ : ℤ) ≠ -(δ : ℤ) := fun e ↦ ne (Units.ext e)
      have := Int.isUnit_iff.mp σ.isUnit
      have := Int.isUnit_iff.mp δ.isUnit
      omega
    exact (forced _ selected).trans (forced _ tu).symm
  · let shape := fun U : Finset (Fin K.H.d → ℚ) ↦
      (∀ w ∈ U, w ∈ shared K.H X) ∧
      (∀ Z : Side, let A := Matrix.of fun i
          (u : ↥((Z.labels X).image (overQ K.H.C).col ∪ U)) ↦ D.onSide Z u.val i
        A.IsTotallyUnimodular ∧ UnitColumns A) ∧
      ∀ c, (overQ K.H.C).col c ∈ shared K.H X →
        (overQ K.H.C).col c ∈ U ∨ -(overQ K.H.C).col c ∈ U
    change shape (D.T (coordinatesAtASeparation_aux_sign D))
    rw [show D.T (coordinatesAtASeparation_aux_sign D) = D.T η by simp [T,separatorColumns,h]]
    exact hη

end

section

open IP.Greedy

variable {Ω : Type} {E : Env Ω} {a b d n : Ω → ℕ}

theorem coordinatesAtASeparation_aux_append
    {f : ∀ u, Fin (a u) → Fin (n u)} {g : ∀ u, Fin (b u) → Fin (n u)}
    (hf : SP E (fun u ↦ .indices fun i ↦ (f u i).val))
    (hg : SP E (fun u ↦ .indices fun i ↦ (g u i).val)) :
    SP E (fun u ↦ .indices fun i ↦ (Fin.append (f u) (g u) i).val) :=
  Run.concat (U := fun u ↦ Fin (n u)) (encode := fun _ i ↦ .idx i.val) (x := f) (y := g) hf hg

theorem coordinatesAtASeparation_aux_sub
    {A B : ∀ u, Matrix (Fin (d u)) (Fin (n u)) ℚ}
    (ha : SP E (fun u ↦ .mat (A u))) (hb : SP E (fun u ↦ .mat (B u)))
    (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .mat (A u - B u)) := by
  refine ha.len.vec fun F l hi ↦ (hn.pull l).vector fun G k hj ↦ ?_
  exact ((((ha.pull l).line hi).pull k).entry hj).subQ ((((hb.pull l).line hi).pull k).entry hj)

private theorem coordinatesAtASeparation_aux_inv
    {A : ∀ u, Matrix (Fin (d u)) (Fin (d u)) ℤ}
    (ha : SP E (fun u ↦ .mat (overQ (A u)))) (det : ∀ u, IsUnit (A u).det) :
    SP E (fun u ↦ .mat (overQ (A u)⁻¹)) := by
  refine (ha.invertQ fun u ↦ ?_).congr fun u ↦
    congrArg Value.mat (privateBasesAndResiduals_aux_inv _ (det u))
  rw [propertiesOfTUMatrices_aux_det]
  exact Int.cast_ne_zero.mpr (det u).ne_zero

private theorem coordinatesAtASeparation_aux_growRun
    {C : ∀ u, Matrix (Fin (d u)) (Fin (n u)) ℚ}
    {S T : ∀ u, Finset (Fin (n u))}
    (hc : SP E (fun u ↦ .mat (C u))) (hs : SP E (fun u ↦ .mask (S u)))
    (ht : SP E (fun u ↦ .mask (T u))) :
    SP E (fun u ↦ .mask (coordinatesAtASeparation_aux_grow (C u) (S u) (T u))) := by
  refine (((hc.transposed hs.len).greedyScan ht.selectedList hs).inter
    hs.findingSeparation_aux_otherShore).congr fun u ↦ congrArg Value.mask ?_
  ext i
  simp [coordinatesAtASeparation_aux_grow]

variable {m ν : Ω → ℕ} {H : ∀ u, Host (m u)}
  {X : ∀ u, Finset (Fin (H u).h)}
  (dim : ∀ u, finrank ℚ (shared (H u) (X u)) = ν u)

private theorem coordinatesAtASeparation_aux_sideRun
    (hc : SP E (fun u ↦ .mat (overQ (H u).C))) (hx : SP E (fun u ↦ .mask (X u)))
    (Z : Side) :
    (SP E (fun u ↦ .indices fun i ↦ (coordinatesAtASeparation_aux_I (dim u) Z i).val)) ∧
    (SP E (fun u ↦ .indices fun i ↦ (coordinatesAtASeparation_aux_J (dim u) Z i).val)) := by
  have hz : SP E (fun u ↦ .mask (Z.labels (X u))) := by
    cases Z
    · exact hx
    · exact hx.findingSeparation_aux_otherShore
  have hi := coordinatesAtASeparation_aux_growRun hc
    ((hc.transposed hx.len).greedyBasis hz.findingSeparation_aux_otherShore) hz
  have hj := coordinatesAtASeparation_aux_growRun hc hi hz
  exact ⟨hi.orderedIndices (fun u ↦ (coordinatesAtASeparation_aux_side (dim u) Z).2.2.1),
    hj.orderedIndices (fun u ↦ (coordinatesAtASeparation_aux_side (dim u) Z).2.2.2.1)⟩

private theorem coordinatesAtASeparation_aux_labelRun
    (hc : SP E (fun u ↦ .mat (overQ (H u).C))) (hx : SP E (fun u ↦ .mask (X u)))
    (Z : Side) :
    SP E (fun u ↦ .indices fun i ↦ (coordinatesAtASeparation_aux_labels (dim u) Z i).val) := by
  have hi := coordinatesAtASeparation_aux_append
    (coordinatesAtASeparation_aux_sideRun dim hc hx .X).1
    (coordinatesAtASeparation_aux_sideRun dim hc hx .Y).1
  have hj := coordinatesAtASeparation_aux_append hi
    (coordinatesAtASeparation_aux_sideRun dim hc hx Z).2
  refine hj.congr fun u ↦ Value.vec_eq (coordinatesAtASeparation_aux_sum (dim u)) ?_
  intro i j eq
  obtain ⟨k,rfl⟩ := (coordinatesAtASeparation_aux_order (dim u)).surjective j
  have h : i = finSumFinEquiv (Sum.map finSumFinEquiv id k) := Fin.ext eq
  rw [h]
  simp only [coordinatesAtASeparation_aux_labels,Function.comp_apply,Equiv.symm_apply_apply]
  rcases k with (k|k)|k <;> simp

private theorem coordinatesAtASeparation_aux_Wrun
    (hc : SP E (fun u ↦ .mat (overQ (H u).C))) (hx : SP E (fun u ↦ .mask (X u))) :
    SP E (fun u ↦ .mat (overQ (coordinatesAtASeparation_aux_W (dim u)))) := by
  obtain ⟨hi,hj⟩ := coordinatesAtASeparation_aux_sideRun dim hc hx .X
  have ht := coordinatesAtASeparation_aux_labelRun dim hc hx .Y
  have hm := coordinatesAtASeparation_aux_inv
    (A := fun u ↦ (H u).C.submatrix id (coordinatesAtASeparation_aux_labels (dim u) .Y))
    (hc.pickColumns ht) (fun u ↦ coordinatesAtASeparation_aux_unit (dim u) .Y)
  have hn := hc.pickColumns hj
  have hs : SP E (fun u ↦ .indices fun i ↦
      (coordinatesAtASeparation_aux_order (dim u) (.inl (.inl i))).val) :=
    hi.len.vec fun _ _ h ↦ h
  have hp := (hm.matrixMul hn hj.len).pickRows hs
  refine (coordinatesAtASeparation_aux_sub hn ((hc.pickColumns hi).matrixMul hp hj.len)
    hj.len).congr fun u ↦ congrArg Value.mat ?_
  rw [coordinatesAtASeparation_aux_Wq,← privateBasesAndResiduals_aux_inv _
    (coordinatesAtASeparation_aux_unit (dim u) .Y)]
  rfl

private theorem coordinatesAtASeparation_aux_Qrun
    (hc : SP E (fun u ↦ .mat (overQ (H u).C))) (hx : SP E (fun u ↦ .mask (X u))) :
    SP E (fun u ↦ .mat (overQ (coordinatesAtASeparation_aux_Q (dim u)))) := by
  have hi := coordinatesAtASeparation_aux_append
    (coordinatesAtASeparation_aux_sideRun dim hc hx .X).1
    (coordinatesAtASeparation_aux_sideRun dim hc hx .Y).1
  have hw := coordinatesAtASeparation_aux_Wrun dim hc hx
  refine hc.len.vec fun F l hi' ↦ ?_
  have hp := ((hc.pickColumns hi).pull l).line hi'
  refine (hp.appendArray ((hw.pull l).line hi')).congr fun u ↦
    Value.vec_eq (coordinatesAtASeparation_aux_sum (dim u.1)) ?_
  intro i j he
  obtain ⟨k,rfl⟩ := (coordinatesAtASeparation_aux_order (dim u.1)).surjective j
  have h : i = finSumFinEquiv (Sum.map finSumFinEquiv id k) := Fin.ext he
  rw [h]
  rcases k with (k|k)|k <;>
    simp [coordinatesAtASeparation_aux_Q,overQ]

private theorem coordinatesAtASeparation_aux_positions
    (hc : SP E (fun u ↦ .mat (overQ (H u).C))) (hx : SP E (fun u ↦ .mask (X u))) :
    (∀ Z : Side, SP E (fun u ↦ .indices fun i ↦
      (coordinatesAtASeparation_aux_pos (dim u) (.inl ⟨Z,i⟩)).val)) ∧
    (SP E (fun u ↦ .indices fun j ↦ (coordinatesAtASeparation_aux_pos (dim u) (.inr j)).val)) := by
  have px := (coordinatesAtASeparation_aux_sideRun dim hc hx .X).1.len
  have py := (coordinatesAtASeparation_aux_sideRun dim hc hx .Y).1.len
  have n := (coordinatesAtASeparation_aux_sideRun dim hc hx .X).2.len
  constructor
  · rintro (_|_)
    · exact px.vec fun _ _ h ↦ h
    · exact py.vec fun _ l h ↦ (px.pull l).add h
  exact n.vec fun _ l h ↦ ((px.add py).pull l).add h

private theorem coordinatesAtASeparation_aux_pairRun
    {r : Ω → ℕ} {f g : ∀ u, Fin (r u) → ℕ}
    (hf : SP E (fun u ↦ .indices (f u))) (hg : SP E (fun u ↦ .indices (g u))) :
    SP E (fun u ↦ .vec (r u) fun i ↦ .pair (.idx (f u i)) (.idx (g u i))) :=
  hf.len.vec fun _ l h ↦ ((hf.pull l).indexAt h).both ((hg.pull l).indexAt h)

private theorem coordinatesAtASeparation_aux_trialRun
    {D : ∀ u, Coordinates (H u) (X u) (ν u)}
    (hc : SP E (fun u ↦ .mat (overQ (H u).C))) (hx : SP E (fun u ↦ .mask (X u)))
    (hq : SP E (fun u ↦ .mat (overQ (D u).Q)))
    (hp : SP E (fun u ↦ .indices fun i ↦ ((D u).pos (.inl ⟨Side.X,i⟩)).val))
    (hw : SP E (fun u ↦ .indices fun i ↦ ((D u).pos (.inr i)).val))
    (η : ℤˣ) :
    SP E (fun u ↦ .rat (findingSeparation_aux_search.mass
      (coordinatesAtASeparation_aux_trial (D u) η))) := by
  have hi := coordinatesAtASeparation_aux_append hp hw
  have hiq := coordinatesAtASeparation_aux_inv hq fun u ↦ (D u).det
  have h := (hiq.representingSeparation_aux_matrixMulZ hc hx.len).representingSeparation_aux_rowsZ hi
  have old := h.representingSeparation_aux_columnsZ (hx.orderedIndices fun _ ↦ rfl)
  let v := fun u ↦ Fin.append (fun _ : Fin (privateSize (H u) (X u) (ν u) .X) ↦ (0 : ℤ))
      (fun j : Fin (ν u) ↦ if j.val = 0 then 1 else (η : ℤ))
  have h₁ : SP E (fun u ↦ .vec (privateSize (H u) (X u) (ν u) .X) fun _ ↦ .rat (0 : ℚ)) :=
    hp.len.vec fun _ _ _ ↦ Run.zeroQ _
  have h₂ : SP E (fun u ↦ .vec (ν u) fun j ↦ .rat (if j.val = 0 then 1 else (η : ℤ))) := by
    refine hw.len.vec fun F l hj ↦ ?_
    exact ((hj.eq (Run.zero F)).ite (Run.oneQ F) (Run.literal F (η : ℤ))).congr fun i ↦ by
      split <;> simp_all only
  have hv : SP E (fun u ↦ .rats fun i ↦ (v u i : ℚ)) := by
    refine (h₁.appendArray h₂).congr fun u ↦ congrArg (Value.vec _) ?_
    funext i
    induction i using Fin.addCases <;> simp [v]
  have fresh : SP E (fun u ↦ .mat (overQ (Matrix.of fun i (_ : Fin 1) ↦ v u i))) := by
    refine hi.len.vec fun F l hi' ↦ (Run.one F).vector fun G k _ ↦ ?_
    exact ((hv.pull l).entry hi').pull k
  exact (old.representingSeparation_aux_appendColumnsZ fresh).representingSeparation_aux_massProgram
    (hx.card.add (Run.one E))

end

section

open IP.Greedy

variable {Ω : Type} {E : Env Ω} {a b d n : Ω → ℕ}

variable {m ν : Ω → ℕ} {H : ∀ u, Host (m u)}
  {X : ∀ u, Finset (Fin (H u).h)}

private theorem coordinatesAtASeparation_aux_signRun
    {D : ∀ u, Coordinates (H u) (X u) (ν u)}
    (hc : SP E (fun u ↦ .mat (overQ (H u).C))) (hx : SP E (fun u ↦ .mask (X u)))
    (hq : SP E (fun u ↦ .mat (overQ (D u).Q)))
    (hp : SP E (fun u ↦ .indices fun i ↦ ((D u).pos (.inl ⟨Side.X,i⟩)).val))
    (hw : SP E (fun u ↦ .indices fun i ↦ ((D u).pos (.inr i)).val)) :
    SP E (fun u ↦ .bit (decide (coordinatesAtASeparation_aux_sign (D u) = 1))) ∧
    SP E (fun u ↦ .rat (coordinatesAtASeparation_aux_sign (D u) : ℤ)) := by
  have t := coordinatesAtASeparation_aux_trialRun (D := D) hc hx hq hp hw
  have h := (t 1).leQ (t (-1))
  constructor
  · refine h.iff fun u ↦ ?_
    simp only [coordinatesAtASeparation_aux_sign,Int.cast_le]
    split <;> simp_all only [iff_self]
    decide
  refine (h.ite (Run.oneQ E) (Run.literal E (-1))).congr fun u ↦ ?_
  simp only [coordinatesAtASeparation_aux_sign,Int.cast_le]
  split <;> simp

private theorem coordinatesAtASeparation_aux_colsRun
    {D : ∀ u, Coordinates (H u) (X u) (ν u)} {η : Ω → ℤˣ}
    (hq : SP E (fun u ↦ .mat (overQ (D u).Q)))
    (hw : SP E (fun u ↦ .indices fun i ↦ ((D u).pos (.inr i)).val))
    (hs : SP E (fun u ↦ .rat (η u : ℤ))) :
    SP E (fun u ↦ .list .rats ((D u).separatorColumns (η u))) := by
  have cols : SP E (fun u ↦ .vec (ν u) fun j ↦ .rats ((D u).w j)) := by
    refine hw.len.vec fun F l hj ↦ ?_
    refine ((hq.pull l).matrixColumn ((hw.pull l).indexAt hj)).congr fun i ↦ ?_
    exact congrArg Value.rats ((D i.1).sharedCols i.2)
  let total := fun u ↦ ∑ j, if j.val = 0 then (D u).w j else ((η u : ℤ) : ℚ) • (D u).w j
  have extra : SP E (fun u ↦ .rats (total u)) := by
    refine hq.len.vector fun F l hi ↦ ?_
    have q : SP F (fun i ↦ .rat (∑ j, if j.val = 0 then (D i.1).w j i.2
        else ((η i.1 : ℤ) : ℚ) * (D i.1).w j i.2)) := by
      refine (hw.len.pull l).sumQ fun G k hj ↦ ?_
      have hv := ((cols.pull (k.trans l)).get (i := Sigma.snd) hj).entry (hi.pull k)
      refine ((hj.eq (Run.zero G)).ite hv ((hs.pull (k.trans l)).mulQ hv)).congr fun i ↦ ?_
      split <;> rfl
    refine q.congr fun i ↦ congrArg Value.rat ?_
    simp only [total,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    split <;> rfl
  have list := Run.toList (x := fun u ↦ (D u).w) (e := fun _ ↦ Value.rats) cols
  have one := Run.singleton (a := total) (e := fun _ ↦ Value.rats) extra
  refine ((hw.len.eq (Run.const E 2)).ite (list.append one) list).congr fun u ↦ ?_
  unfold Coordinates.separatorColumns
  split <;> rfl

private theorem coordinatesAtASeparation_aux_read
    {v : ∀ u, Fin (n u) → ℚ} {f : ∀ u, Fin (a u) → Fin (n u)}
    (hv : SP E (fun u ↦ .rats (v u))) (hi : SP E (fun u ↦ .indices fun j ↦ (f u j).val)) :
    SP E (fun u ↦ .rats (v u ∘ f u)) :=
  hi.len.vector fun _ l hj ↦ (hv.pull l).entry ((hi.pull l).indexAt hj)

private theorem coordinatesAtASeparation_aux_plusRun
    {D : ∀ u, Coordinates (H u) (X u) (ν u)} {η : Ω → ℤˣ} (Z : Side)
    (hc : SP E (fun u ↦ .mat (overQ (H u).C))) (hx : SP E (fun u ↦ .mask (X u)))
    (hq : SP E (fun u ↦ .mat (overQ (D u).Q)))
    (hp : SP E (fun u ↦ .indices fun i ↦ ((D u).pos (.inl ⟨Z,i⟩)).val))
    (hw : SP E (fun u ↦ .indices fun i ↦ ((D u).pos (.inr i)).val))
    (hs : SP E (fun u ↦ .list .rats ((D u).separatorColumns (η u)))) :
    SP E (fun u ↦ (D u).plusOutput Z (η u)) := by
  have hq' := hq.invertQ fun u ↦ isUnit_iff_ne_zero.mp (privateBasesAndResiduals_aux_unit (D u))
  have hz : SP E (fun u ↦ .mask (Z.labels (X u))) := by
    cases Z
    · exact hx
    · exact hx.findingSeparation_aux_otherShore
  have hi := hz.orderedIndices fun _ ↦ rfl
  refine Run.both (Q := fun _ _ ↦ True) (hi.len.vec ?_) ?_
  · intro F l hj
    have v := (hq'.pull l).mulVec ((hc.pull l).matrixColumn ((hi.pull l).indexAt hj))
    exact (coordinatesAtASeparation_aux_read v (hp.pull l)).both
      (coordinatesAtASeparation_aux_read v (hw.pull l))
  refine hs.len.vec fun F l hj ↦ ?_
  have v := (hq'.pull l).mulVec ((hs.pull l).listGet (i := Sigma.snd) hj)
  exact (coordinatesAtASeparation_aux_read v (hp.pull l)).both
    (coordinatesAtASeparation_aux_read v (hw.pull l))

private theorem coordinatesAtASeparation_aux_member {m : ℕ} (H : Host m)
    (X : Finset (Fin H.h)) (c : Fin H.h) :
    rankOf (overQ H.C) (insert c X) = rankOf (overQ H.C) X ↔
      (overQ H.C).col c ∈ spanOf (overQ H.C) X := by
  have le : spanOf (overQ H.C) X ≤ spanOf (overQ H.C) (insert c X) :=
    span_mono (overQ H.C)ᵀ (Finset.subset_insert ..)
  constructor
  · intro h
    rw [Submodule.eq_of_le_of_finrank_eq le h.symm]
    exact Submodule.subset_span ⟨_,Finset.mem_insert_self ..,rfl⟩
  intro h
  apply congrArg (fun U : RationalSpace (Fin H.d) ↦ finrank ℚ U)
  refine le_antisymm (span_le (overQ H.C)ᵀ ?_) le
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl|hi
  · exact h
  exact Submodule.subset_span ⟨_,hi,rfl⟩

theorem coordinatesAtASeparation_aux_anchorRun
    (hh : SP E (fun u ↦ (H u).input)) (hx : SP E (fun u ↦ .mask (X u))) :
    SP E (fun u ↦ .bit (decide (SpansAnchors (H u) (X u)))) := by
  have hc : SP E (fun u ↦ .mat (overQ (H u).C)) := hh.snd.fst
  have tab := hh.snd.snd
  have ht : SP E (fun u ↦ .bit (decide (∀ j k (h : j < k),
      (overQ (H u).C).col ((H u).anchor j k h) ∈ spanOf (overQ (H u).C) (X u)))) := by
    refine tab.len.all fun F l hj ↦ (tab.len.pull l).all fun G r hk ↦ ?_
    let cmp := fun i : Steps (fun i : Steps m ↦ m i.1) ↦ i.1.2 < i.2
    have t : SP G (fun i ↦ .bit (decide (cmp i))) := (hj.pull r).lt hk
    apply t.branch
    · let s := G.on_lift cmp
      let idx := fun i : {i // cmp i} ↦ (H i.val.1.1).anchor i.val.1.2 i.val.2 i.property
      have hv : SP (G.on cmp) (fun i ↦ .idx (idx i).val) := by
        have h := ((((tab.pull l).get (i := Sigma.snd) hj).pull r).get (i := Sigma.snd) hk).pull s
        have hp : SP (G.on cmp) (fun i ↦ .pair (.idx (idx i).val)
            (.bit (decide ((H i.val.1.1).ω (difference i.val.1.2 i.val.2) =
              (overQ (H i.val.1.1).C).col (idx i))))) := by
          refine h.congr fun i ↦ ?_
          rw [dite_eq_left (show i.val.1.2 < i.val.2 from i.property)]
        exact hp.fst
      have a := hc.pull (s.trans (r.trans l))
      have x := hx.pull (s.trans (r.trans l))
      refine ((findingSeparations_aux_readRank a (x.insert hv)).eq
        (findingSeparations_aux_readRank a x)).iff fun i ↦ ?_
      rw [coordinatesAtASeparation_aux_member]
      exact ⟨fun h _ ↦ h, fun h ↦ h i.property⟩
    exact (Run.yes _).congr fun i ↦ by
      have h : ¬ i.val.1.2 < i.val.2 := i.property
      simp [h]
  exact ht.congr fun u ↦ by simp only [SpansAnchors]; congr 1; exact decide_eq_decide.mpr Iff.rfl

theorem coordinatesAtASeparation_aux_program
    (dim : ∀ u, finrank ℚ (shared (H u) (X u)) = ν u)
    (hh : SP E (fun u ↦ (H u).input)) (hx : SP E (fun u ↦ .mask (X u))) :
    SP E (fun u ↦ (coordinatesAtASeparation_aux_coordinates (dim u)).encode
      (coordinatesAtASeparation_aux_sign (coordinatesAtASeparation_aux_coordinates (dim u)))) := by
  let D := fun u ↦ coordinatesAtASeparation_aux_coordinates (dim u)
  let η := fun u ↦ coordinatesAtASeparation_aux_sign (D u)
  have hc : SP E (fun u ↦ .mat (overQ (H u).C)) := hh.snd.fst
  have hq : SP E (fun u ↦ .mat (overQ (D u).Q)) := coordinatesAtASeparation_aux_Qrun dim hc hx
  obtain ⟨hp,hw⟩ := coordinatesAtASeparation_aux_positions dim hc hx
  have basis (Z : Side) : SP E (fun u ↦ (D u).privateOutput Z) :=
    coordinatesAtASeparation_aux_pairRun (coordinatesAtASeparation_aux_sideRun dim hc hx Z).1 (hp Z)
  have hj := coordinatesAtASeparation_aux_pairRun
    (coordinatesAtASeparation_aux_sideRun dim hc hx .X).2 hw
  obtain ⟨hs,he⟩ := coordinatesAtASeparation_aux_signRun (D := D) hc hx hq (hp .X) hw
  have ht := coordinatesAtASeparation_aux_colsRun (D := D) (η := η) hq hw he
  have plus (Z : Side) := coordinatesAtASeparation_aux_plusRun (D := D) (η := η)
    Z hc hx hq (hp Z) hw ht
  exact (coordinatesAtASeparation_aux_anchorRun hh hx).both
    ((hq.both (((basis .X).both (basis .Y)).both hj)).both
      ((hs.both ht).both ((plus .X).both (plus .Y))))

theorem coordinatesAtASeparation_aux_words {N : Ω → ℕ}
    (hm : Time N m) (hd : Time N (fun u ↦ (H u).d)) (hh : Time N (fun u ↦ (H u).h)) :
    Time N (fun u ↦ (H u).input.words) := by
  refine WordCost.pair (hh.add (.const 1)) (WordCost.pair ?_ ?_)
  · exact WordCost.vec hd (WordCost.vec (hh.pull Sigma.fst) (.const 1))
  refine WordCost.vec hm (WordCost.vec (hm.pull Sigma.fst) ?_)
  refine (((hh.pull (Sigma.fst : Steps m → Ω)).pull Sigma.fst).add (.const 3)).mono fun i ↦ ?_
  split
  · rename_i h
    simp only [Value.words]
    have := ((H i.1.1).anchor i.1.2 i.2 h).isLt
    omega
  simp [Value.words]

end
end GroupOptimization.DeltaModularIP
end

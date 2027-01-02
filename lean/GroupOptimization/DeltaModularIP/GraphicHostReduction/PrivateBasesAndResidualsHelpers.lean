import GroupOptimization.DeltaModularIP.GraphicHostReduction.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open GraphicHost

section

variable {m : ℕ} (H : Host m)

theorem coordinatesAtASeparation_aux_add (i j k : Fin m) :
    H.ω (difference i j) + H.ω (difference j k) = H.ω (difference i k) := by
  rw [← map_add]
  apply congrArg H.ω
  apply Subtype.ext
  exact sub_add_sub_cancel _ _ _

theorem coordinatesAtASeparation_aux_rev (i j : Fin m) :
    H.ω (difference i j) = -H.ω (difference j i) := by
  rw [← map_neg]
  apply congrArg H.ω
  apply Subtype.ext
  exact (neg_sub _ _).symm

theorem coordinatesAtASeparation_aux_anchor (X : Finset (Fin H.h)) (j k : Fin m)
    (lt : j < k) :
    H.ω (difference j k) ∈ spanOf (overQ H.C) X ↔
      (overQ H.C).col (H.anchor j k lt) ∈ spanOf (overQ H.C) X := by
  rcases H.anchored j k lt with e|e <;> rw [e]; simp

private theorem coordinatesAtASeparation_aux_either (X : Finset (Fin H.h)) :
    SpansAnchors H X ∨ SpansAnchors H Xᶜ := by
  let U := spanOf (overQ H.C) X
  let V := spanOf (overQ H.C) Xᶜ
  have ordered (j k) (lt : j < k) : H.ω (difference j k) ∈ U ∨ H.ω (difference j k) ∈ V := by
    by_cases h : H.anchor j k lt ∈ X
    · exact Or.inl ((coordinatesAtASeparation_aux_anchor H X j k lt).mpr
        (Submodule.subset_span ⟨_,h,rfl⟩))
    exact Or.inr ((coordinatesAtASeparation_aux_anchor H Xᶜ j k lt).mpr
      (Submodule.subset_span ⟨_,Finset.mem_compl.mpr h,rfl⟩))
  have cover (j k) : H.ω (difference j k) ∈ U ∨ H.ω (difference j k) ∈ V := by
    rcases lt_trichotomy j k with lt|rfl|gt
    · exact ordered _ _ lt
    · left
      have e : difference j j = 0 := Subtype.ext (sub_self _)
      rw [e,map_zero]; exact U.zero_mem
    rw [coordinatesAtASeparation_aux_rev]
    exact (ordered _ _ gt).imp (fun h ↦ U.neg_mem h) (fun h ↦ V.neg_mem h)
  by_cases h : SpansAnchors H X
  · exact Or.inl h
  unfold SpansAnchors at h
  push Not at h
  obtain ⟨i,j,lt,hij⟩ := h
  have no := mt (coordinatesAtASeparation_aux_anchor H X i j lt).mp hij
  have ij := (cover i j).resolve_left no
  have all (k) : H.ω (difference i k) ∈ V := by
    rcases cover i k with hik|hik
    · have jk := (cover k j).resolve_left (fun hk ↦ no
        (coordinatesAtASeparation_aux_add H i k j ▸ U.add_mem hik hk))
      rw [← coordinatesAtASeparation_aux_add H i j k,
        coordinatesAtASeparation_aux_rev H j k]
      exact V.add_mem ij (V.neg_mem jk)
    exact hik
  right
  intro a b hab
  apply (coordinatesAtASeparation_aux_anchor H Xᶜ a b hab).mp
  rw [← coordinatesAtASeparation_aux_add H a i b,coordinatesAtASeparation_aux_rev H a i]
  exact V.add_mem (V.neg_mem (all a)) (all b)

theorem coordinatesAtASeparation_aux_unique (X : Finset (Fin H.h))
    (low : finrank ℚ (shared H X) < m - 1) :
    SpansAnchors H X ↔ ¬ SpansAnchors H Xᶜ := by
  refine ⟨?_,fun no ↦ (coordinatesAtASeparation_aux_either H X).resolve_right no⟩
  intro left right
  let j : Fin m := ⟨m-1,by omega⟩
  let f : Fin (m-1) → Fin m := fun i ↦ ⟨i.val,by omega⟩
  have lt (i) : f i < j := i.isLt
  have inj : Function.Injective f := fun _ _ h ↦ Fin.ext (congrArg (Fin.val (n := m)) h)
  let a := fun i ↦ difference (f i) j
  have li : LinearIndependent ℚ a := by
    rw [Fintype.linearIndependent_iff]
    intro b hb i
    have e := congrArg (fun x : zeroSum m ↦ (x : Fin m → ℚ) (f i)) hb
    simpa [a,difference,Finset.sum_apply,Pi.single_apply,(lt i).ne,(lt i).ne',
      inj.eq_iff] using e
  have sub : Submodule.span ℚ (Set.range (H.ω ∘ a)) ≤ shared H X := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨(coordinatesAtASeparation_aux_anchor H X _ _ (lt i)).mpr (left _ _ _),
      (coordinatesAtASeparation_aux_anchor H Xᶜ _ _ (lt i)).mpr (right _ _ _)⟩
  have bound := Submodule.finrank_mono sub
  rw [finrank_span_eq_card (li.map' H.ω (LinearMap.ker_eq_bot.mpr H.injective)),
    Fintype.card_fin] at bound
  exact low.not_ge bound

end

section

open Coordinates

variable {m : ℕ} {H : Host m} {X : Finset (Fin H.h)} {ν : ℕ}
    (D : Coordinates H X ν) {Z : Side}

theorem privateBasesAndResiduals_aux_unit :
    IsUnit (overQ D.Q).det := by
  rw [propertiesOfTUMatrices_aux_det]
  exact D.det.map (Int.castRingHom ℚ)

def privateBasesAndResiduals_aux_part (Z : Side) :=
  (read ℚ (fun i ↦ D.pos (.inl ⟨Z,i⟩))).comp (overQ D.Q)⁻¹.mulVecLin

def privateBasesAndResiduals_aux_common :=
  (read ℚ (fun i ↦ D.pos (.inr i))).comp (overQ D.Q)⁻¹.mulVecLin

private theorem privateBasesAndResiduals_aux_col (i) :
    (overQ D.Q)⁻¹ *ᵥ (overQ D.Q).col i = Pi.single i 1 := by
  rw [← col_mul_eq_mulVec_col, nonsing_inv_mul _ (privateBasesAndResiduals_aux_unit D),
    ← mulVec_single_one,one_mulVec]

theorem privateBasesAndResiduals_aux_I (Z : Side) (i) :
    (overQ D.Q)⁻¹ *ᵥ (overQ H.C).col (D.I Z i) =
      Pi.single (D.pos (.inl ⟨Z,i⟩)) 1 := by
  rw [← privateBasesAndResiduals_aux_col]
  congr 1
  exact funext fun j ↦ congrArg (fun t : ℤ ↦ (t : ℚ)) (congrFun (D.privateCols Z i).symm j)

theorem privateBasesAndResiduals_aux_w (j) :
    (overQ D.Q)⁻¹ *ᵥ D.w j = Pi.single (D.pos (.inr j)) 1 := by
  rw [← D.sharedCols,privateBasesAndResiduals_aux_col]

private theorem privateBasesAndResiduals_aux_span
    (dim : finrank ℚ (shared H X) = ν) :
    Submodule.span ℚ (Set.range D.w) = shared H X := by
  have li : LinearIndependent ℚ D.w := by
    rw [show D.w = (overQ D.Q).col ∘ D.pos ∘ Sum.inr from funext fun i ↦ (D.sharedCols i).symm]
    exact (linearIndependent_col_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (privateBasesAndResiduals_aux_unit D))).comp _ (D.pos.injective.comp Sum.inr_injective)
  exact Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr D.inShared))
    (by rw [finrank_span_eq_card li,Fintype.card_fin,dim])

theorem privateBasesAndResiduals_aux_zero
    (dim : finrank ℚ (shared H X) = ν) {u} (hu : u ∈ shared H X) (Z : Side) :
    D.part Z u = 0 := by
  have le : shared H X ≤ LinearMap.ker (privateBasesAndResiduals_aux_part D Z) := by
    rw [← privateBasesAndResiduals_aux_span D dim]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change D.part Z (D.w i) = 0
    ext j
    simp [part,privateBasesAndResiduals_aux_w]
  exact le hu

theorem privateBasesAndResiduals_aux_other
    (dim : finrank ℚ (shared H X) = ν) {Z' : Side} (ne : Z ≠ Z')
    {u} (hu : u ∈ spanOf (overQ H.C) (Z.labels X)) : D.part Z' u = 0 := by
  have le : spanOf (overQ H.C) (Z.labels X) ≤
      LinearMap.ker (privateBasesAndResiduals_aux_part D Z') := by
    rw [(D.splits Z).1]
    refine sup_le (Submodule.span_le.mpr ?_) (fun _ h ↦ privateBasesAndResiduals_aux_zero D dim h _)
    rintro _ ⟨i,rfl⟩
    change D.part Z' ((overQ H.C).col (D.I Z i)) = 0
    ext j
    simp [part,privateBasesAndResiduals_aux_I,ne.symm]
  exact le hu

theorem privateBasesAndResiduals_aux_mem (c : Z.labels X) :
    (overQ H.C).col c.val ∈ spanOf (overQ H.C) (Z.labels X) :=
  Submodule.subset_span ⟨c.val,c.property,rfl⟩

theorem privateBasesAndResiduals_aux_eq {u v}
    (p : ∀ Z, D.part Z u = D.part Z v) (c : D.common u = D.common v) : u = v := by
  have e : (overQ D.Q)⁻¹ *ᵥ u = (overQ D.Q)⁻¹ *ᵥ v := by
    ext i
    obtain ⟨⟨Z,j⟩|j,rfl⟩ := D.pos.surjective i
    · exact congrFun (p Z) j
    · exact congrFun c j
  have h := congrArg (fun x ↦ overQ D.Q *ᵥ x) e
  simpa only [mulVec_mulVec,mul_nonsing_inv _ (privateBasesAndResiduals_aux_unit D),one_mulVec] using h

private theorem privateBasesAndResiduals_aux_shared {u : Fin H.d → ℚ}
    (p : ∀ Z, D.part Z u = 0) : u ∈ shared H X := by
  let s := ∑ j, D.common u j • D.w j
  have eq : (overQ D.Q)⁻¹ *ᵥ s = (overQ D.Q)⁻¹ *ᵥ u := by
    unfold s
    rw [mulVec_sum]
    simp_rw [mulVec_smul, privateBasesAndResiduals_aux_w]
    ext i
    obtain ⟨⟨Z,j⟩|j,rfl⟩ := D.pos.surjective i
    · simpa [Finset.sum_apply,Pi.single_apply,part] using (congrFun (p Z) j).symm
    · simp [Finset.sum_apply,Pi.single_apply,common]
  have es : s = u := privateBasesAndResiduals_aux_eq D (fun _ ↦ by unfold part; rw [eq])
    (by unfold common; rw [eq])
  rw [← es]
  exact Submodule.sum_mem _ fun j _ ↦ (shared H X).smul_mem _ (D.inShared j)

def privateBasesAndResiduals_aux_indices (Z : Side) :
    Fin (privateSize H X ν Z) ↪ ↥(Z.labels X) :=
  ⟨fun i ↦ ⟨D.I Z i,D.inside Z i⟩, fun _ _ e ↦ (D.I Z).injective (congrArg Subtype.val e)⟩

theorem privateBasesAndResiduals_aux_id (Z : Side) :
    (D.privateMatrix Z).submatrix id (privateBasesAndResiduals_aux_indices D Z) = 1 := by
  ext i j
  change D.part Z ((overQ H.C).col (D.I Z j)) i = _
  simp [part,privateBasesAndResiduals_aux_I,Pi.single_apply,Matrix.one_apply]

def privateBasesAndResiduals_aux_basis (Z : Side) : D.PrivateBasis Z :=
  ⟨privateBasesAndResiduals_aux_indices D Z,by rw [privateBasesAndResiduals_aux_id,det_one]; simp⟩

variable {D}

def privateBasesAndResiduals_aux_lift (B : D.PrivateBasis Z) :=
  (overQ H.C).submatrix id (fun i ↦ (B.B i).val)

def privateBasesAndResiduals_aux_project (B : D.PrivateBasis Z) :=
  LinearMap.id (R := ℚ) (M := Fin H.d → ℚ) -
    (privateBasesAndResiduals_aux_lift B).mulVecLin.comp
      (B.matrix⁻¹.mulVecLin.comp (privateBasesAndResiduals_aux_part D Z))

theorem privateBasesAndResiduals_aux_rho (B : D.PrivateBasis Z) (c : Z.labels X) :
    B.ρ c = privateBasesAndResiduals_aux_project B ((overQ H.C).col c.val) := by
  let θ := B.matrix⁻¹ *ᵥ (D.privateMatrix Z).col c
  change _ - _ = (overQ H.C).col c.val - privateBasesAndResiduals_aux_lift B *ᵥ θ
  congr 1
  ext i
  simp [Finset.sum_apply,mulVec,dotProduct,θ,privateBasesAndResiduals_aux_lift,Matrix.col,mul_comm]

theorem privateBasesAndResiduals_aux_in
    (dim : finrank ℚ (shared H X) = ν) (B : D.PrivateBasis Z) (c : Z.labels X) :
    B.ρ c ∈ shared H X := by
  apply privateBasesAndResiduals_aux_shared D
  intro Z'
  let θ := B.matrix⁻¹ *ᵥ (D.privateMatrix Z).col c
  change privateBasesAndResiduals_aux_part D Z' (_ - ∑ i, θ i • _) = 0
  rw [map_sub,map_sum]
  simp_rw [map_smul]
  by_cases h : Z = Z'
  · subst Z'
    apply sub_eq_zero.mpr
    have e : B.matrix *ᵥ θ = (D.privateMatrix Z).col c := by
      rw [show θ = _ from rfl, mulVec_mulVec, mul_nonsing_inv B.matrix (isUnit_iff_ne_zero.mpr B.nonsingular),
        one_mulVec]
    rw [show privateBasesAndResiduals_aux_part D Z ((overQ H.C).col c.val) =
      (D.privateMatrix Z).col c from rfl, ← e]
    ext i
    simp only [mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have van (j : Z.labels X) :
      privateBasesAndResiduals_aux_part D Z' ((overQ H.C).col j.val) = 0 :=
    privateBasesAndResiduals_aux_other D dim h (privateBasesAndResiduals_aux_mem j)
  simp [van]

theorem privateBasesAndResiduals_aux_spans
    (dim : finrank ℚ (shared H X) = ν) (B : D.PrivateBasis Z) :
    Submodule.span ℚ (Set.range B.ρ) = shared H X := by
  refine le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr
    (privateBasesAndResiduals_aux_in dim B))) ?_
  have eq : Set.range B.ρ = privateBasesAndResiduals_aux_project B ''
      ((overQ H.C).col '' (Z.labels X : Set (Fin H.h))) := by
    rw [Set.image_image, show B.ρ = privateBasesAndResiduals_aux_project B ∘
      (overQ H.C).col ∘ (Subtype.val : ↥(Z.labels X) → Fin H.h) from
        funext (privateBasesAndResiduals_aux_rho B),← Function.comp_assoc,
      Set.range_comp,Subtype.range_val]
    rfl
  rw [eq,← Submodule.map_span]
  intro u hu
  refine ⟨u,show u ∈ spanOf _ _ from (show shared H X ≤ spanOf (overQ H.C) (Z.labels X)
    by rw [(D.splits Z).1]; exact le_sup_right) hu,?_⟩
  change u - privateBasesAndResiduals_aux_lift B *ᵥ B.matrix⁻¹ *ᵥ D.part Z u = u
  rw [privateBasesAndResiduals_aux_zero D dim hu,mulVec_zero,mulVec_zero,sub_zero]

abbrev privateBasesAndResiduals_aux_rows (H : Host m) (X : Finset (Fin H.h)) (ν : ℕ) :=
  Fin (privateSize H X ν .X) ⊕ Fin (privateSize H X ν .Y)

theorem privateBasesAndResiduals_aux_det_clear {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {d : ℕ} (e : I ⊕ J ≃ Fin d)
    (P : Matrix (Fin d) I ℚ) (N R : Matrix (Fin d) J ℚ)
    (h : ∀ j, ∃ θ, N.col j - R.col j = P *ᵥ θ) :
    ((fromCols P N).submatrix e id).det = ((fromCols P R).submatrix e id).det := by
  choose θ hθ using h
  let T := Matrix.of fun i j ↦ θ j i
  have eq : (fromCols P N) = fromCols P R * (fromBlocks 1 T 0 1 : Matrix (I ⊕ J) (I ⊕ J) ℚ) := by
    erw [fromCols_mul_fromBlocks P R (1 : Matrix I I ℚ) T 0 1,Matrix.mul_one,Matrix.mul_one,Matrix.mul_zero,add_zero]
    have he : N = P * T + R := by
      ext i j
      exact congrFun (sub_eq_iff_eq_add.mp (hθ j)) i
    rw [he]
  erw [eq,submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id,det_mul,
    det_fromBlocks_zero₂₁,det_one,det_one,one_mul,mul_one]

theorem privateBasesAndResiduals_aux_sign {x : ℚ} :
    x ∈ Set.range SignType.cast ↔ x = 0 ∨ |x| = 1 := by
  constructor
  · rintro ⟨s,rfl⟩
    cases s <;> simp
  rintro (rfl|h)
  · exact ⟨0,rfl⟩
  rcases abs_eq (by norm_num : (0 : ℚ) ≤ 1) |>.mp h with h|h
  · exact ⟨1,h.symm⟩
  · exact ⟨SignType.neg,by simpa using h.symm⟩

theorem privateBasesAndResiduals_aux_choice
    (dim : finrank ℚ (shared H X) = ν) (B : D.PrivateBasis Z) :
    ∃ c : Fin ν → ↥(Z.labels X), (Matrix.of fun i j ↦ D.common (B.ρ (c j)) i).det ≠ 0 := by
  let A := Matrix.of fun i j ↦ D.common (B.ρ j) i
  have sp : Submodule.span ℚ (Set.range A.col) = ⊤ := by
    change Submodule.span ℚ (Set.range (privateBasesAndResiduals_aux_common D ∘ B.ρ)) = _
    rw [Set.range_comp,← Submodule.map_span,privateBasesAndResiduals_aux_spans dim,
      ← privateBasesAndResiduals_aux_span D dim,Submodule.map_span,← Set.range_comp]
    have eq : privateBasesAndResiduals_aux_common D ∘ D.w =
        (1 : Matrix (Fin ν) (Fin ν) ℚ).col := by
      ext j i
      change D.common (D.w j) i = _
      simp [common,privateBasesAndResiduals_aux_w,Pi.single_apply,Matrix.col,Matrix.one_apply]
    rw [eq,← range_mulVecLin,show (1 : Matrix (Fin ν) (Fin ν) ℚ).mulVecLin = LinearMap.id by
      ext; simp,LinearMap.range_id]
  have li : LinearIndependent ℚ Aᵀ.col := by
    change LinearIndependent ℚ A.row
    rw [linearIndependent_iff_card_eq_finrank_span]
    change Fintype.card (Fin ν) = finrank ℚ (Submodule.span ℚ (Set.range A.row))
    rw [← rank_eq_finrank_span_row,rank_eq_finrank_span_cols,sp,finrank_top,finrank_pi]
  obtain ⟨f,hf⟩ := (BinaryMatroids.independent_iff_square Aᵀ).mp li
  rw [← transpose_submatrix,det_transpose] at hf
  exact ⟨f,hf⟩

theorem privateBasesAndResiduals_aux_inv {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (h : IsUnit A.det) : (overQ A)⁻¹ = overQ A⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [overQ,overQ,← Matrix.map_mul,nonsing_inv_mul _ h,Matrix.map_one _ (map_zero _) (map_one _)]

end
end GroupOptimization.DeltaModularIP
end

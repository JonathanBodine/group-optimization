import GroupOptimization.DeltaModularIP.GraphicHostReduction.PrivateBasesAndResidualsHelpers
import GroupOptimization.DeltaModularIP.GraphicHostReduction.PropertiesOfTUMatrices

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open GraphicHost

section

open Coordinates

variable {m : ℕ} {H : Host m} {X : Finset (Fin H.h)} {ν : ℕ}
    (D : Coordinates H X ν) {Z : Side}

variable {D}

private def privateBasesAndResiduals_aux_order (D : Coordinates H X ν) :
    privateBasesAndResiduals_aux_rows H X ν ⊕ Fin ν ≃ Fin H.d :=
  Equiv.trans (Equiv.sumCongr
    (show privateBasesAndResiduals_aux_rows H X ν ≃ (Σ Z, Fin (privateSize H X ν Z)) from
      { toFun := Sum.elim (fun i ↦ ⟨Side.X,i⟩) (fun i ↦ ⟨Side.Y,i⟩)
        invFun := fun ⟨Z,i⟩ ↦ match Z with
          | .X => .inl i
          | .Y => .inr i
        left_inv := by rintro (_|_) <;> rfl
        right_inv := by rintro ⟨_|_,i⟩ <;> rfl }) (Equiv.refl _)) D.pos

private theorem privateBasesAndResiduals_aux_full (D : Coordinates H X ν)
    {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ Fin H.d) (f : I → Fin H.h) :
    (((overQ D.Q)⁻¹ * (overQ H.C).submatrix id f).submatrix e id).det ∈
      Set.range SignType.cast := by
  have eq : ((overQ D.Q)⁻¹ * (overQ H.C).submatrix id f).submatrix e id =
      ((overQ D.Q)⁻¹).submatrix e e * (overQ (H.C.submatrix e f)) := by
    rw [submatrix_mul _ _ _ e _ e.bijective]
    rfl
  have hq : |(overQ D.Q).det| = 1 := by
    rw [propertiesOfTUMatrices_aux_det]
    exact_mod_cast (show |D.Q.det| = 1 by
      rcases Int.isUnit_iff.mp D.det with h|h <;> simp [h])
  rw [eq,det_mul,det_submatrix_equiv_self,det_nonsing_inv,Ring.inverse_eq_inv,propertiesOfTUMatrices_aux_det (H.C.submatrix e f),
    privateBasesAndResiduals_aux_sign,abs_mul,abs_inv,hq,inv_one,one_mul]
  obtain ⟨s,hs⟩ := (isTotallyUnimodular_iff_fintype H.C).mp H.tu I e f
  rw [← hs]
  cases s <;> simp

set_option maxHeartbeats 800000 in
private theorem privateBasesAndResiduals_aux_mixed (D : Coordinates H X ν)
    (dim : finrank ℚ (shared H X) = ν)
    (F : Fin (privateSize H X ν .X) → ↥X)
    (G : Fin (privateSize H X ν .Y) → ↥(Xᶜ))
    (u : Fin ν → Fin H.d → ℚ) (hu : ∀ j, u j ∈ shared H X)
    (gap : ∀ j, ∃ c, ∃ θ : privateBasesAndResiduals_aux_rows H X ν → ℚ,
      (overQ H.C).col c - u j =
        (overQ H.C).submatrix id (Sum.elim (Subtype.val ∘ F) (Subtype.val ∘ G)) *ᵥ θ) :
    ((D.privateMatrix .X).submatrix id F).det *
      ((D.privateMatrix .Y).submatrix id G).det *
      (Matrix.of fun i j ↦ D.common (u j) i).det ∈ Set.range SignType.cast := by
  choose c θ hθ using gap
  let e := privateBasesAndResiduals_aux_order D
  let A := overQ H.C
  let f := Sum.elim (Subtype.val ∘ F) (Subtype.val ∘ G)
  let L := (overQ D.Q)⁻¹
  let P := L * A.submatrix id f
  let N := L * A.submatrix id c
  let R := L * (Matrix.of fun i j ↦ u j i)
  have det := privateBasesAndResiduals_aux_full D e (Sum.elim f c)
  rw [show (overQ H.C).submatrix id (Sum.elim f c) =
    fromCols (A.submatrix id f) (A.submatrix id c) by ext i (j|j) <;> rfl, mul_fromCols] at det
  have clr (j) : ∃ t, N.col j - R.col j = P *ᵥ t := by
    refine ⟨θ j,?_⟩
    unfold N R P
    rw [col_mul_eq_mulVec_col,col_mul_eq_mulVec_col,← mulVec_sub,← mulVec_mulVec]
    exact congrArg (L *ᵥ ·) (hθ j)
  change ((fromCols P N).submatrix e id).det ∈ _ at det
  rw [privateBasesAndResiduals_aux_det_clear e P N R clr] at det
  let V := fromBlocks ((D.privateMatrix .X).submatrix id F) 0 0
    ((D.privateMatrix .Y).submatrix id G)
  let U := Matrix.of fun i j ↦ D.common (u j) i
  have eq : (fromCols P R).submatrix e id =
      fromBlocks V 0 (P.submatrix (e ∘ Sum.inr) id) U := by
    have pc (j) : P.col j = L *ᵥ A.col (f j) := col_mul_eq_mulVec_col
    have rc (j) : R.col j = L *ᵥ u j := col_mul_eq_mulVec_col
    ext ((i|i)|i) ((j|j)|j)
    · exact congrFun (pc (.inl j)) (e (.inl (.inl i)))
    · exact (congrFun (pc (.inr j)) _).trans (congrFun
        (privateBasesAndResiduals_aux_other D dim (show Side.Y ≠ .X by intro e; cases e)
          (privateBasesAndResiduals_aux_mem (Z := .Y) (G j))) i)
    · exact (congrFun (rc j) _).trans (congrFun (privateBasesAndResiduals_aux_zero D dim (hu j) .X) i)
    · exact (congrFun (pc (.inl j)) _).trans (congrFun
        (privateBasesAndResiduals_aux_other D dim (show Side.X ≠ .Y by intro e; cases e)
          (privateBasesAndResiduals_aux_mem (Z := .X) (F j))) i)
    · exact congrFun (pc (.inr j)) (e (.inl (.inr i)))
    · exact (congrFun (rc j) _).trans (congrFun (privateBasesAndResiduals_aux_zero D dim (hu j) .Y) i)
    · rfl
    · rfl
    · exact congrFun (rc j) (e (.inr i))
  rw [eq,det_fromBlocks_zero₁₂,show V = _ from rfl,det_fromBlocks_zero₁₂] at det
  exact det

private theorem privateBasesAndResiduals_aux_gap
    (F : Fin (privateSize H X ν .X) → ↥X)
    (G : Fin (privateSize H X ν .Y) → ↥(Xᶜ))
    (B : D.PrivateBasis Z)
    (incl : ∀ i, (B.B i).val ∈ Set.range (Sum.elim (Subtype.val ∘ F) (Subtype.val ∘ G)))
    (x : Z.labels X) :
    ∃ c, ∃ θ : privateBasesAndResiduals_aux_rows H X ν → ℚ,
      (overQ H.C).col c - B.ρ x =
        (overQ H.C).submatrix id (Sum.elim (Subtype.val ∘ F) (Subtype.val ∘ G)) *ᵥ θ := by
  let f := Sum.elim (Subtype.val ∘ F) (Subtype.val ∘ G)
  let P := (overQ H.C).submatrix id f
  refine ⟨x.val,?_⟩
  suffices (overQ H.C).col x.val - B.ρ x ∈ LinearMap.range P.mulVecLin from
    let ⟨z,hz⟩ := this
    ⟨z,hz.symm⟩
  rw [range_mulVecLin,PrivateBasis.ρ]
  rw [sub_sub_cancel]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  obtain ⟨j,hj⟩ := incl i
  exact ⟨j,congrArg (overQ H.C).col hj⟩

private theorem privateBasesAndResiduals_aux_cancel {x y : ℚ}
    (h : x * y ∈ Set.range SignType.cast) (hy : y ∈ Set.range SignType.cast) (nz : y ≠ 0) :
    x ∈ Set.range SignType.cast := by
  rw [privateBasesAndResiduals_aux_sign] at h hy ⊢
  rw [mul_eq_zero,abs_mul,hy.resolve_left nz,mul_one] at h
  tauto

private theorem privateBasesAndResiduals_aux_minors (D : Coordinates H X ν)
    (dim : finrank ℚ (shared H X) = ν) (Z : Side)
    (F : Fin (privateSize H X ν Z) → ↥(Z.labels X)) :
    ((D.privateMatrix Z).submatrix id F).det ∈ Set.range SignType.cast := by
  cases Z with
  | X =>
    let B := privateBasesAndResiduals_aux_basis D .Y
    obtain ⟨y,ny⟩ := privateBasesAndResiduals_aux_choice dim B
    have test (G : Fin (privateSize H X ν .X) → ↥X) :=
      privateBasesAndResiduals_aux_mixed D dim G (privateBasesAndResiduals_aux_indices D .Y)
        (fun j ↦ B.ρ (y j)) (fun j ↦ privateBasesAndResiduals_aux_in dim B _)
        (fun j ↦ privateBasesAndResiduals_aux_gap _ _ B (fun i ↦ ⟨.inr i,rfl⟩) (y j))
    have h := test F
    have t := test (privateBasesAndResiduals_aux_indices D .X)
    simp only [privateBasesAndResiduals_aux_id,det_one,mul_one,one_mul] at h t
    exact privateBasesAndResiduals_aux_cancel h t ny
  | Y =>
    let B := privateBasesAndResiduals_aux_basis D .X
    obtain ⟨x,nx⟩ := privateBasesAndResiduals_aux_choice dim B
    have test (G : Fin (privateSize H X ν .Y) → ↥(Xᶜ)) :=
      privateBasesAndResiduals_aux_mixed D dim (privateBasesAndResiduals_aux_indices D .X) G
        (fun j ↦ B.ρ (x j)) (fun j ↦ privateBasesAndResiduals_aux_in dim B _)
        (fun j ↦ privateBasesAndResiduals_aux_gap _ _ B (fun i ↦ ⟨.inl i,rfl⟩) (x j))
    have h := test F
    have t := test (privateBasesAndResiduals_aux_indices D .Y)
    simp only [privateBasesAndResiduals_aux_id,det_one,mul_one,one_mul] at h t
    exact privateBasesAndResiduals_aux_cancel h t nx

private theorem privateBasesAndResiduals_aux_integral (D : Coordinates H X ν) (Z : Side) :
    ∃ M : Matrix (Fin (privateSize H X ν Z)) (Z.labels X) ℤ, overQ M = D.privateMatrix Z := by
  refine ⟨(D.Q⁻¹ * H.C).submatrix (fun i ↦ D.pos (.inl ⟨Z,i⟩)) Subtype.val,?_⟩
  have h : (overQ D.Q)⁻¹ * overQ H.C = overQ (D.Q⁻¹ * H.C) := by
    rw [privateBasesAndResiduals_aux_inv D.Q D.det]
    exact Matrix.map_mul.symm
  ext i j
  change (overQ (D.Q⁻¹ * H.C)) _ j.val = ((overQ D.Q)⁻¹ *ᵥ (overQ H.C).col j.val) _
  rw [← h, ← col_mul_eq_mulVec_col]
  rfl

private theorem privateBasesAndResiduals_aux_tu (D : Coordinates H X ν)
    (dim : finrank ℚ (shared H X) = ν) (Z : Side) : (D.privateMatrix Z).IsTotallyUnimodular := by
  obtain ⟨M,eq⟩ := privateBasesAndResiduals_aux_integral D Z
  let e := Fintype.equivFin ↥(Z.labels X)
  have tu : TU (M.submatrix id e.symm) := by
    apply (propertiesOfTUMatrices _).1
    · refine ⟨e ∘ privateBasesAndResiduals_aux_indices D Z,?_⟩
      ext i j
      apply Int.cast_injective (α := ℚ)
      have he := privateBasesAndResiduals_aux_id D Z
      rw [← eq] at he
      simpa [submatrix_apply,overQ,Matrix.one_apply] using congrArg (fun A ↦ A i j) he
    · intro J
      have t := privateBasesAndResiduals_aux_minors D dim Z (e.symm ∘ J)
      rw [← eq] at t
      obtain ⟨s,hs⟩ := t
      refine ⟨s,Int.cast_injective (α := ℚ) ?_⟩
      rw [SignType.intCast_cast, Int.cast_det]
      exact hs
  have ht : TU M := by
    have t := tu.submatrix id e
    simpa [submatrix_submatrix] using t
  rw [← eq,isTotallyUnimodular_iff]
  intro k i j
  obtain ⟨s,hs⟩ := (isTotallyUnimodular_iff _).mp ht k i j
  exact ⟨s,by rw [← SignType.intCast_cast,hs,Int.cast_det]; rfl⟩

private theorem privateBasesAndResiduals_aux_integer (B : D.PrivateBasis Z)
    (hB : B.matrix.det = 1 ∨ B.matrix.det = -1) (c : Z.labels X) :
    ∃ z : Fin H.d → ℤ, (overQ D.Q)⁻¹ *ᵥ B.ρ c = fun i ↦ (z i : ℚ) := by
  obtain ⟨M,eq⟩ := privateBasesAndResiduals_aux_integral D Z
  let P := M.submatrix id B.B
  have hp : B.matrix = overQ P := by rw [PrivateBasis.matrix,← eq]; rfl
  have hu : IsUnit P.det := by
    rw [hp,propertiesOfTUMatrices_aux_det] at hB
    rw [Int.isUnit_iff]
    exact_mod_cast hB
  let z := P⁻¹ *ᵥ M.col c
  have hz : B.matrix⁻¹ *ᵥ (D.privateMatrix Z).col c = fun i ↦ (z i : ℚ) := by
    rw [hp,privateBasesAndResiduals_aux_inv _ hu,← eq]
    ext i
    simp [z,overQ,mulVec,dotProduct,Matrix.col]
  let y := H.C.col c.val - ∑ i, z i • H.C.col (B.B i).val
  have hy : B.ρ c = fun i ↦ (y i : ℚ) := by
    unfold PrivateBasis.ρ
    rw [hz]
    ext i
    simp [y,overQ,Finset.sum_apply,Matrix.col]
  refine ⟨D.Q⁻¹ *ᵥ y,?_⟩
  rw [privateBasesAndResiduals_aux_inv _ D.det,hy]
  ext i
  simp [overQ,mulVec,dotProduct]

end

/-- Claim 1 in the proof of Lemma F.5 (Private bases and residuals). Assume the
configuration, least separation and basis of (ii) fixed in that proof. Private
bases have determinant ±1, private matrices are TU, mixed residual determinants
are 0 or ±1, and residuals have integral coordinates and span Uₓᵧ at each basis. -/
theorem privateBasesAndResiduals {b : Block} (K : Configuration b) (ν : ℕ)
    (X : Finset (Fin K.H.h)) (least : LeastSeparation K.H ν X) (D : Coordinates K.H X ν) :
    (∀ Z, (∀ B : D.PrivateBasis Z, B.matrix.det = 1 ∨ B.matrix.det = -1) ∧
      (D.privateMatrix Z).IsTotallyUnimodular) ∧
    (∀ (B : D.PrivateBasis .X) (B' : D.PrivateBasis .Y) (a : ℕ), a ≤ ν →
      ∀ (x : Fin ν → ↥X) (y : Fin ν → ↥(Xᶜ)),
        -- Read the first a entries of x and the last ν − a entries of y, allowing repeats.
        let u := fun j ↦ if j.val < a then B.ρ (x j) else B'.ρ (y j)
        (Matrix.of fun i j ↦ D.common (u j) i).det ∈ Set.range SignType.cast) ∧
    (∀ Z (B : D.PrivateBasis Z) c, ∃ z : Fin K.H.d → ℤ,
      (overQ D.Q)⁻¹ *ᵥ B.ρ c = fun i ↦ (z i : ℚ)) ∧
    (∀ Z (B : D.PrivateBasis Z), Submodule.span ℚ (Set.range B.ρ) = shared K.H X) := by
  have dim : finrank ℚ (shared K.H X) = ν := least.2.1.1
  have units (Z) (B : D.PrivateBasis Z) : B.matrix.det = 1 ∨ B.matrix.det = -1 := by
    have h : B.matrix.det ∈ Set.range SignType.cast := privateBasesAndResiduals_aux_minors D dim Z B.B
    rw [privateBasesAndResiduals_aux_sign] at h
    exact (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp (h.resolve_left B.nonsingular)
  refine ⟨fun Z ↦ ⟨units Z,privateBasesAndResiduals_aux_tu D dim Z⟩,?_,
    fun Z B ↦ privateBasesAndResiduals_aux_integer B (units Z B),
    fun _ B ↦ privateBasesAndResiduals_aux_spans dim B⟩
  intro B B' a _ x y u
  have h := privateBasesAndResiduals_aux_mixed D dim B.B B'.B u
    (by intro j; unfold u; split <;> exact privateBasesAndResiduals_aux_in dim _ _)
    (by
      intro j
      unfold u
      split
      · exact privateBasesAndResiduals_aux_gap _ _ B (fun i ↦ ⟨.inl i,rfl⟩) _
      · exact privateBasesAndResiduals_aux_gap _ _ B' (fun i ↦ ⟨.inr i,rfl⟩) _)
  have bx : |B.matrix.det| = 1 := (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mpr (units _ B)
  have by' : |B'.matrix.det| = 1 := (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mpr (units _ B')
  unfold Coordinates.PrivateBasis.matrix at bx by'
  rw [privateBasesAndResiduals_aux_sign,mul_eq_zero,mul_eq_zero,abs_mul,abs_mul,bx,by',
    one_mul,one_mul] at h
  rw [privateBasesAndResiduals_aux_sign]
  exact h.imp_left (fun t ↦ t.resolve_left (not_or.mpr ⟨B.nonsingular,B'.nonsingular⟩))

end GroupOptimization.DeltaModularIP
end

import GeneralDeltaIP.Paper2.CommonJoint

/-! # The quotient order is the multiplier of every joint pivot -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Common

open Matrix Module Saturation Cap Binary GroupConstrainedIP

variable {ι : Type} {L R : Submodule ℚ (ι → ℚ)} [Fintype ι]

open Intersection

namespace Joint
variable {h a b : ℕ} (U : Joint L R h a b)

theorem order : (U.basis.toMatrix U.rows).det.natAbs = index L R := by
  unfold index G
  rw [← U.span]
  have e := Submodule.natAbs_det_basis_change U.basis _ (Basis.span U.independent_Z)
  have he : (fun i ↦ ((Basis.span U.independent_Z i).val)) = U.rows := by
    ext i
    rw [Basis.span_apply]
  change (U.basis.det (fun i ↦ (Basis.span U.independent_Z i).val)).natAbs = _ at e
  rw [he,Basis.det_apply] at e
  exact e

theorem factor : U.T =
    (U.basis.toMatrix U.rows)ᵀ.map (Int.castRingHom ℚ) * display U.basis := by
  ext i j
  have e := congrArg (fun z : integralPoints (L ⊔ R) ↦ z.val j) (U.basis.sum_repr (U.rows i))
  simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
    smul_eq_mul] at e
  simp only [values,← e,Matrix.mul_apply,Matrix.map_apply,Int.coe_castRingHom,transpose_apply,
    Basis.toMatrix_apply,display,Matrix.of_apply,Int.cast_sum,Int.cast_mul]

theorem scale (I : Idx h a b → ι) :
    |(U.T.submatrix id I).det| =
      (index L R : ℚ) * |((display U.basis).submatrix id I).det| := by
  rw [U.factor,submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id,det_mul,abs_mul]
  congr 1
  change |(((U.basis.toMatrix U.rows)ᵀ.map fun a ↦ (a : ℚ))).det| = _
  rw [← Int.cast_det,det_transpose,← Int.cast_abs,← Int.natCast_natAbs,U.order,Int.cast_natCast]

include U in
theorem positive : 0 < index L R := by
  obtain ⟨I,hI⟩ := (MinorBounds.independent_iff_square U.Tᵀ).mp U.independent
  rw [← transpose_submatrix,det_transpose] at hI
  have h := abs_pos.mpr hI
  rw [U.scale] at h
  exact Nat.pos_of_ne_zero fun hz ↦ by simp [hz] at h

theorem lower {I : Idx h a b → ι} (ne : (U.T.submatrix id I).det ≠ 0) :
    (index L R : ℚ) ≤ |(U.T.submatrix id I).det| := by
  rw [U.scale,display_det]
  refine le_mul_of_one_le_right (by positivity) ?_
  have h := abs_pos.mpr ne
  rw [U.scale,display_det] at h
  by_contra! lt
  have h1 := Nat.cast_lt_one.mp lt
  simp [h1] at h

end Joint
end GroupOptimization.GeneralDeltaIP.Paper.S2.Common

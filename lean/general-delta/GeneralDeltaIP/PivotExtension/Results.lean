import GroupOptimization.GroupConstrainedIP.Lemmas.IntegralBases

/-! # Extending a chosen pivot

For the intersection estimate in fact 4970cce357ec2835(2), keep the
chosen columns on the common rows. Eliminate their entries from the
additional rows and select a full minor of the resulting residual.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Intersection

open Matrix GroupConstrainedIP.MinorBounds

variable {K A E : Type} [Fintype K] [Fintype A]

private theorem independent_residual (Z : Matrix K E ℚ) (X : Matrix A E ℚ)
    (L : Matrix A K ℚ) (h : LinearIndependent ℚ (fromRows Z X).row) :
    LinearIndependent ℚ (X - L * Z).row := by
  have he (v : A → ℚ) : Sum.elim (-(v ᵥ* L)) v ᵥ* fromRows Z X = v ᵥ* (X - L * Z) := by
    rw [vecMul_fromRows, Sum.elim_comp_inl, Sum.elim_comp_inr, neg_vecMul, vecMul_vecMul,
      vecMul_sub, sub_eq_add_neg, add_comm]
  apply vecMul_injective_iff.mp
  intro u v huv
  have h' := vecMul_injective_iff.mpr h ((he u).trans (huv.trans (he v).symm))
  exact funext fun i ↦ congrFun h' (Sum.inr i)

theorem extend_pivot [Fintype E] [DecidableEq K] [DecidableEq A]
    (Z : Matrix K E ℚ) (X : Matrix A E ℚ) (I : K → E)
    (hz : (Z.submatrix id I).det ≠ 0) (h : LinearIndependent ℚ (fromRows Z X).row) :
    ∃ J : A → E, ((fromRows Z X).submatrix id (Sum.elim I J)).det ≠ 0 := by
  let P := Z.submatrix id I
  let L := X.submatrix id I * P⁻¹
  let Y := X - L * Z
  have hy : LinearIndependent ℚ Yᵀ.col := independent_residual Z X L h
  obtain ⟨J, hj⟩ := (independent_iff_square Yᵀ).mp hy
  rw [← transpose_submatrix, det_transpose] at hj
  have he : (fromRows Z X).submatrix id (Sum.elim I J) =
      fromBlocks P (Z.submatrix id J) (X.submatrix id I) (X.submatrix id J) := by
    ext (i | i) (j | j) <;> rfl
  let _ : Invertible P := invertibleOfIsUnitDet P (isUnit_iff_ne_zero.mpr hz)
  refine ⟨J, ?_⟩
  rw [he, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  exact mul_ne_zero hz hj

end GroupOptimization.GeneralDeltaIP.Intersection

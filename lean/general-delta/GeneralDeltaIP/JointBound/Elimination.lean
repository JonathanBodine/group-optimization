import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Algebra.Order.Field.Rat

/-! # Eliminating a shared row block

Eliminating the rows of `Z` on columns `I` commutes with stacking the
remaining rows. A maximal minor bound on a stack therefore controls
the minors of the residual, divided by the pivot magnitude.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Intersection.JointBound

open Matrix

variable {K A B C E : Type} [Fintype K] [DecidableEq K]
  (Z : Matrix K E ℚ) (X : Matrix A E ℚ) (Y : Matrix B E ℚ) (I : K → E)

def residual (J : C → E) : Matrix A C ℚ :=
  X.submatrix id J - X.submatrix id I * (Z.submatrix id I)⁻¹ * Z.submatrix id J

theorem residual_fromRows (J : C → E) :
    residual Z (fromRows X Y) I J =
      fromRows (residual Z X I J) (residual Z Y I J) := by
  ext (i | i) j <;> rfl

variable [Fintype A] [DecidableEq A]

theorem det_shared (J : A → E) (hZ : (Z.submatrix id I).det ≠ 0) :
    ((fromRows Z X).submatrix id (Sum.elim I J)).det =
      (Z.submatrix id I).det * (residual Z X I J).det := by
  have block : (fromRows Z X).submatrix id (Sum.elim I J) =
      fromBlocks (Z.submatrix id I) (Z.submatrix id J)
        (X.submatrix id I) (X.submatrix id J) := by
    ext (i | i) (j | j) <;> rfl
  let _ : Invertible (Z.submatrix id I) :=
    invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hZ)
  rw [block, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  rfl

theorem residual_bound (J : C → E) {x : ℚ} (hZ : (Z.submatrix id I).det ≠ 0)
    (hX : ∀ e : K ⊕ A → E, |((fromRows Z X).submatrix id e).det| ≤ x)
    (e : A → C) :
    |((residual Z X I J)ᵀ.submatrix e id).det| ≤ x / |(Z.submatrix id I).det| := by
  have h := hX (Sum.elim I (J ∘ e))
  rw [det_shared Z X I _ hZ, abs_mul] at h
  change |(residual Z X I (J ∘ e))ᵀ.det| ≤ _
  rw [det_transpose, le_div_iff₀ (abs_pos.mpr hZ), mul_comm]
  exact h

end GroupOptimization.GeneralDeltaIP.Intersection.JointBound

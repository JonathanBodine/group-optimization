import GeneralDeltaIP.JointBound.Elimination
import GeneralDeltaIP.Laplace.Results

/-! # A product bound for two matrices with shared rows

This is the determinant estimate in fact 4970cce357ec2835(2). The same
pivot occurs twice in the Laplace bound on the residuals. One copy
restores the determinant of the full stack, leaving the other as the
factor measuring the shared rows.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Intersection

open Matrix JointBound

theorem shared_bound {K A B E : Type} [Fintype K] [Fintype A] [Fintype B]
    [DecidableEq K] [DecidableEq A] [DecidableEq B]
    (Z : Matrix K E ℚ) (X : Matrix A E ℚ) (Y : Matrix B E ℚ)
    (I : K → E) (J : A ⊕ B → E) (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hZ : (Z.submatrix id I).det ≠ 0)
    (hX : ∀ e : K ⊕ A → E, |((fromRows Z X).submatrix id e).det| ≤ x)
    (hY : ∀ e : K ⊕ B → E, |((fromRows Z Y).submatrix id e).det| ≤ y) :
    |(Z.submatrix id I).det| *
        |((fromRows Z (fromRows X Y)).submatrix id (Sum.elim I J)).det| ≤
      (Nat.choose (Fintype.card A + Fintype.card B) (Fintype.card A) : ℚ) * x * y := by
  have hd := abs_pos.mpr hZ
  have h := laplace (residual Z X I J)ᵀ (residual Z Y I J)ᵀ
    (x / |(Z.submatrix id I).det|) (y / |(Z.submatrix id I).det|)
    (div_nonneg hx hd.le) (div_nonneg hy hd.le)
    (residual_bound Z X I J hZ hX) (residual_bound Z Y I J hZ hY)
  rw [← transpose_fromRows, det_transpose, ← mul_div_assoc _ x _, div_mul_div_comm,
    le_div_iff₀ (mul_pos hd hd)] at h
  rw [det_shared Z _ I J hZ, residual_fromRows, abs_mul, ← mul_assoc, mul_comm]
  exact h

end GroupOptimization.GeneralDeltaIP.Intersection

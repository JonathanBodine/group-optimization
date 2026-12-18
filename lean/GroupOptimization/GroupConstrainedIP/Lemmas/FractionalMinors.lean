import GroupOptimization.GroupConstrainedIP.Lemmas.RecoveringTwoTUMatrices
import GroupOptimization.Affine.Fraction

/-! # Scaled minors in basis coordinates -/

namespace GroupOptimization.GroupConstrainedIP.Affine

export GroupOptimization.Polyhedra (sign_iff_abs_le)
export GroupOptimization.Affine (Ternary NoTwo Allowed allowed_abs allowed_neg small_equal
  tu_of_congr tu_minor atParam ternary_cases leftOf rightOf int_sign decompose
  left_ternary right_ternary Cross Ratio Scaled whole extra signedRow tu_all)

open Matrix Polyhedra

/-- The obstruction in Claim I.A applies to an arbitrary ternary matrix,
including the integral part of the normalized basis in Claim I.B. -/
theorem tuFromObstruction {p n : ℕ} {T : Mat ℤ p n} (hn : NoTwo T)
    (ht : Ternary T) : TotallyUnimodular T := by
  by_contra bad
  obtain ⟨k,I,J,h⟩ := recoveringTwoTUMatrices.2 T ht bad
  exact hn k I J h

end GroupOptimization.GroupConstrainedIP.Affine

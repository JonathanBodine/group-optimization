import GeneralDeltaChallenges.RankLift
import GeneralDeltaIP.StackedBound.Results
import GeneralDeltaIP.ScaledChart.Shape
import GeneralDeltaIP.Normal.Basic
import GeneralDeltaIP.Regularity.Lift
import GeneralDeltaIP.Complement.Selection

/-!
# Compress the two row spaces after restriction

The scaled chart construction used for the pricing algorithm also
supplies a full-rank stack for the induction on the gain rank.
Using a factorial scale permits a larger cap in the lower-rank problem.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Module Cap

theorem compressedStack : CompressedStack := by
  intro N h r a d T W tu cap dim
  obtain ⟨t,f,ht⟩ := exists_presentation_submatrix T
  let U := T.submatrix f id
  have u : Presents U (rowSpace T) := ht
  have usub : rowSpace U ≤ rowSpace T ⊔ rowSpace W := u.2.le.trans le_sup_left
  obtain ⟨K,hK⟩ := exists_presentation (rowSpace T ⊔ rowSpace W)
  have lim : AtMost (rowSpace K) d := rho_le_iff.mp (by rw [hK.2]; exact cap)
  let P := Normal.matrix d hK.1
  have hp : rowSpace P = rowSpace T ⊔ rowSpace W :=
    (Normal.presentation hK.1 lim).2.trans hK.2
  have pivot : P.submatrix id (Normal.cols hK.1) = (d.factorial : ℤ) • 1 :=
    chart_pivot (overQ K) _ (isUnit_iff_ne_zero.mp (Normal.unit hK.1))
      (Normal.matrix_cast hK.1 lim)
  have add := Complement.correct U P u.1
  have sub : rowSpace U ≤ rowSpace P := by rw [hp]; exact usub
  have eq := add.span.trans ((sup_eq_right.mpr sub).trans hp)
  have ut := tu.submatrix f id
  obtain ⟨nonzero,bound⟩ := stackedBound (C := d) U P _ _ ut sub (Nat.factorial_pos d) pivot
    (by rw [hp]; exact cap) add
  have dim' := (show Presents (stack U (Complement.extra U P)) (rowSpace T ⊔ rowSpace W) from ⟨add.full,eq⟩).dim
  have size : (Complement.added (Complement.retained U P)).card ≤ a := by
    rw [dim',u.dim] at dim
    omega
  refine ⟨_,_,U,_,size,⟨ut,u.1,nonzero,?_⟩,u.2,(Complement.stack_space _ _).symm.trans eq⟩
  exact fun I ↦ (bound I).trans (Nat.mul_le_mul_left d
    (Nat.pow_le_pow_right (Nat.factorial_pos d) size))

end GroupOptimization.GeneralDeltaIP.Gain

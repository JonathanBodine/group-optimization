import GeneralDeltaChallenges.GainPivot
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Solving the gain equation on the selected columns

Use the signed determinant as a divisor of the factorial. The adjugate
then gives an integral solution on the pivot columns. Summing single
coordinates returns it to the original index set.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

theorem solve_pivot (M : Matrix ι E ℤ) (J : ι → E) (d : ℕ)
    (hne : (M.submatrix id J).det ≠ 0) (hle : (M.submatrix id J).det.natAbs ≤ d)
    (b : ι → ℤ) : ∃ u, M *ᵥ u = (d.factorial : ℤ) • b := by
  let A := M.submatrix id J
  have hd : A.det ∣ (d.factorial : ℤ) := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa using Nat.dvd_factorial (Int.natAbs_pos.mpr hne) hle
  obtain ⟨k, hk⟩ := hd
  let v := A.adjugate *ᵥ (k • b)
  have hv : A *ᵥ v = (d.factorial : ℤ) • b := by
    unfold v
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, hk, mul_smul]
  refine ⟨∑ j, Pi.single (J j) (v j), ?_⟩
  rw [← hv, mulVec_sum]
  simp_rw [mulVec_single]
  funext i
  rw [Finset.sum_apply]
  rfl

theorem fullGains_of_pivot {N h r : ℕ}
    (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (J : Fin h ⊕ Fin r → Fin N) (d : ℕ)
    (hne : ((fromRows T W).submatrix id J).det ≠ 0)
    (hle : ((fromRows T W).submatrix id J).det.natAbs ≤ d) :
    FullGains T W d := by
  intro z
  obtain ⟨u, hu⟩ := solve_pivot (fromRows T W) J d hne hle (Sum.elim 0 z)
  rw [fromRows_mulVec] at hu
  refine ⟨u, ?_, ?_⟩
  · funext i
    simpa using congrFun hu (.inl i)
  · funext i
    exact congrFun hu (.inr i)

theorem gainPivot : GainPivot := by
  intro N h r
  exact fullGains_of_pivot

end GroupOptimization.GeneralDeltaIP.Gain

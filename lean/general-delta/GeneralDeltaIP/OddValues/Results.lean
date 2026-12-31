import GeneralDeltaChallenges.OddSteps
import GeneralDeltaIP.OddRatio.Results
import GeneralDeltaIP.Cap.Bounds

/-! # The finite table of all possible pivot readings -/

namespace GroupOptimization.GeneralDeltaIP.OddPivot

open Finset Matrix Cap GroupConstrainedIP

theorem full_of_valid {r n : ℕ} {H : Matrix (Fin r) (Fin n) ℤ} {I : Fin r → Fin n}
    (v : valid H I) : LinearIndependent ℚ (overQ H).row := by
  refine (MinorBounds.independent_iff_square (overQ H)ᵀ).mpr ⟨I,?_⟩
  rw [← transpose_submatrix,det_transpose]
  exact v

theorem values_ok : Values := by
  intro r n D H I v cap i j
  have pres : Presents H (Cap.rowSpace H) := ⟨full_of_valid v,rfl⟩
  have bound := pres.atMost_iff.mp (rho_le_iff.mp cap)
  obtain ⟨nz,ratios⟩ := ratio H I v
  let q := chart H I i j
  let J := Function.update I i j
  have eq : normalized H I * q.num.natAbs = normalized H J * q.den := ratios i j
  have div : q.den ∣ normalized H I := by
    apply q.reduced.symm.dvd_of_dvd_mul_right
    rw [eq]
    exact dvd_mul_left _ _
  have den := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) div
  have num : q.num.natAbs ≤ D := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero nz)
    rw [eq,mul_comm (normalized H J)]
    exact Nat.mul_le_mul den (bound J)
  refine mem_image.mpr ⟨(q.num,q.den),mem_product.mpr ⟨mem_Icc.mpr ?_,
    mem_range.mpr (Nat.lt_succ_of_le (den.trans (bound I)))⟩,Rat.num_div_den q⟩
  dsimp
  omega

end GroupOptimization.GeneralDeltaIP.OddPivot

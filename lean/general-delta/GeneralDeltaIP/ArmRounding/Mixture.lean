import GeneralDeltaChallenges.ArmRounding
import GeneralDeltaIP.BoxRound.Results

/-! # Rounding a mixture of two arm lifts

The kernel equations hold throughout the segment. A strict error
smaller than one preserves every integral value and keeps every
integer rounding of a point in the unit interval binary.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {n h : ℕ} {T : Matrix (Fin h) (Fin n) ℤ} {F J : Finset (Fin n)}
  {u v w : Fin n → ℤ} {t : ℝ}

theorem armMix_kernel (hu : ArmLift T F J u) (hv : ArmLift T F J v) (t : ℝ) :
    realMatrix T *ᵥ armMix u v t = 0 := by
  rw [armMix, mulVec_add, mulVec_smul, mulVec_smul, real_image, real_image, hu.ker, hv.ker]
  ext
  simp [realGain]

theorem armMix_exact (close : ∀ i, |armMix u v t i - (w i : ℝ)| < 1)
    (i : Fin n) {z : ℤ} (eq : armMix u v t i = (z : ℝ)) : w i = z := by
  have hi := close i
  rw [eq, ← Int.cast_sub, ← Int.cast_abs] at hi
  have small : |z - w i| < 1 := by exact_mod_cast hi
  have := abs_lt.mp small
  omega

theorem ArmLift.of_round (hu : ArmLift T F J u) (hv : ArmLift T F J v)
    (lo : 0 ≤ t) (hi : t ≤ 1) (ker : T *ᵥ w = 0)
    (close : ∀ i, |armMix u v t i - (w i : ℝ)| < 1) : ArmLift T F J w := by
  refine ⟨ker, ?_, ?_⟩
  · intro i hF
    have box : 0 ≤ armMix u v t i ∧ armMix u v t i ≤ 1 := by
      rcases hu.bits i hF with a|a <;> rcases hv.bits i hF with b|b <;>
        simp only [armMix, realGain, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b,
          Int.cast_zero, Int.cast_one] <;> constructor <;> linarith
    have near := abs_lt.mp (close i)
    have lb : -1 < w i := by exact_mod_cast (show -1 < (w i : ℝ) by linarith)
    have ub : w i < 2 := by exact_mod_cast (show (w i : ℝ) < 2 by linarith)
    omega
  intro i hJ
  apply armMix_exact close
  simp [armMix, realGain, hu.pins i hJ, hv.pins i hJ]

/-- Subtracting the rounding from the endpoint sum negates the error
relative to the complementary mixture. -/
theorem armMix_complement (close : ∀ i, |armMix u v t i - (w i : ℝ)| < 1) :
    ∀ i, |armMix v u t i - ((u + v - w) i : ℝ)| < 1 := by
  intro i
  have eq : armMix v u t i - ((u + v - w) i : ℝ) = (w i : ℝ) - armMix u v t i := by
    simp [armMix, realGain]
    ring
  rw [eq, abs_sub_comm]
  exact close i

end GroupOptimization.GeneralDeltaIP.Gain

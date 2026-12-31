import GeneralDeltaChallenges.ScaledFace
import GeneralDeltaIP.InteriorHull.Comparison
import GeneralDeltaIP.ThinLift.Transfer

/-!
# Spending half the face margin on a perturbation

The difference of two binary word lifts has coordinates in [-1,1].
Perturbing by one quarter of the reciprocal factorial leaves exactly
the margin required by the scaled support hypothesis. The objective
comparison then divides out the original scaling factor.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h r d C B Q : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {W : Matrix (Fin r) (Fin N) ℤ} {F : Finset (Fin N)}
  {x : Fin N → ℝ} {u w t : Fin r → ℝ} {η : ℝ}

namespace ScaledFace

private theorem lift_site (hu : u ∈ sites T W F Q) :
    ∃ y : Fin N → ℝ, On F y ∧ (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
      realMatrix T *ᵥ y = 0 ∧ realMatrix W *ᵥ y = u := by
  obtain ⟨p, ⟨z, hz, bits, ker, gain⟩, rfl⟩ := hu
  refine ⟨realGain z, fun i hi ↦ by simp [realGain, hz i hi], ?_, ?_, ?_⟩
  · intro i
    rcases bits i with eq | eq <;> simp [realGain, eq]
  · rw [real_image, ker]
    ext
    simp [realGain]
  rw [real_image, gain]

private theorem margin {x y z : ℝ}
    (hx : 1 / (2 * (d.factorial : ℝ)) ≤ x ∧ x ≤ 1 / 2)
    (hy : 0 ≤ y ∧ y ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1) :
    fraction d ≤ x + fraction d * (y - z) ∧ x + fraction d * (y - z) ≤ 1 := by
  have hd : (1 : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
  have eq : 2 * fraction d = 1 / (2 * (d.factorial : ℝ)) := by unfold fraction; ring
  have small : 2 * fraction d ≤ 1 / 2 := by
    rw [eq]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have lo := mul_le_mul_of_nonneg_left (show -1 ≤ y - z by linarith) (Hull.frac_pos d).le
  have hi := mul_le_mul_of_nonneg_left (show y - z ≤ 1 by linarith) (Hull.frac_pos d).le
  constructor <;> linarith

theorem support (face : ScaledFace T F d C) (hx : InFace T F d x)
    (target : realMatrix W *ᵥ x = (C : ℝ) • t) (hc : 0 < C)
    (scale : (C : ℝ) * (2 * η) = fraction d)
    (hu : u ∈ sites T W F Q) (hw : w ∈ sites T W F Q) (c : Fin r → ℝ) :
    ∃ v : Fin r → ℤ, WordGain T W F v ∧
      c ⬝ᵥ t + 2 * η * (c ⬝ᵥ u - c ⬝ᵥ w) ≤ c ⬝ᵥ realGain v := by
  obtain ⟨y, hy, by', ty, wy⟩ := lift_site hu
  obtain ⟨z, hz, bz, tz, wz⟩ := lift_site hw
  let point := x + fraction d • (y - z)
  have off : On F point := fun i hi ↦ by simp [point, hx.1 i hi, hy i hi, hz i hi]
  have box (i) (hi : i ∈ F) : fraction d ≤ point i ∧ point i ≤ 1 :=
    margin (hx.2.1 i hi) (by' i) (bz i)
  have ker : realMatrix T *ᵥ point = 0 := by
    unfold point
    rw [mulVec_add, mulVec_smul, mulVec_sub, hx.2.2, ty, tz]
    simp
  obtain ⟨a, ha, ba, ta, value⟩ := face point off box ker (c ᵥ* realMatrix W)
  refine ⟨W *ᵥ a, ⟨a, ha, ba, ta, rfl⟩, ?_⟩
  unfold point at value
  rw [← dotProduct_mulVec, ← dotProduct_mulVec, real_image, mulVec_add, mulVec_smul,
    mulVec_sub, target, wy, wz, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_sub, smul_eq_mul, smul_eq_mul] at value
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < C by exact_mod_cast hc)
  rw [mul_add, ← mul_assoc, scale]
  exact value

end ScaledFace

end GroupOptimization.GeneralDeltaIP.Gain

import GeneralDeltaIP.SharpCompression.Results
import GeneralDeltaIP.ThinLift.Transfer

/-! # Transporting the solver through exact compression

A supported integral representative at scale one supplies integral
targets for the new gain rows. The class assumption is unchanged
because compression preserves the rational equation space.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Cap Module

def ClassRounds (P : Family) (a d : ℕ) (ε : ℝ) (L : ℕ) : Prop :=
  ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
    r ≤ a → Frame T W d → Fits P T →
    ∀ (x : Fin N → ℝ) (p : Fin r → ℤ),
      (∀ i, 0 ≤ x i ∧ x i ≤ ε) → realMatrix T *ᵥ x = 0 →
      realMatrix W *ᵥ x = (L : ℝ) • realGain p →
      ∃ y : Fin N → ℤ, (∀ i, y i = 0 ∨ y i = 1) ∧ T *ᵥ y = 0 ∧ W *ᵥ y = (L : ℤ) • p

private theorem int_mono {N h t : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {U : Matrix (Fin t) (Fin N) ℤ} {z : Fin N → ℤ}
    (sub : rowSpace U ≤ rowSpace T) (hz : T *ᵥ z = 0) : U *ᵥ z = 0 :=
  int_combined_kernel_mono (by simpa using sub) hz hz

theorem ClassRounds.transfer {P : Family} {N h r a d L : ℕ} {ε : ℝ}
    {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
    (solve : ClassRounds P a d ε L)
    (cap : rho (rowSpace T) ≤ d) (joint : rho (rowSpace T ⊔ rowSpace W) ≤ d)
    (rank : finrank ℚ ↥(rowSpace T ⊔ rowSpace W) - finrank ℚ ↥(rowSpace T) ≤ a)
    (fits : Fits P T) (x : Fin N → ℝ) (z : Fin N → ℤ) (box : ∀ i, 0 ≤ x i ∧ x i ≤ ε)
    (ht : realMatrix T *ᵥ x = 0) (hz : T *ᵥ z = 0)
    (hw : realMatrix W *ᵥ x = (L : ℝ) • realGain (W *ᵥ z)) :
    ∃ y : Fin N → ℤ, (∀ i, y i = 0 ∨ y i = 1) ∧ T *ᵥ y = 0 ∧
      W *ᵥ y = (L : ℤ) • (W *ᵥ z) := by
  obtain ⟨t, s, U, V, hs, frame, top, both⟩ := sharpCompression T W cap joint rank
  have fitsU : Fits P U := by rwa [Fits, top]
  let v := x - (L : ℝ) • realGain z
  have te : realMatrix T *ᵥ v = 0 := by
    unfold v
    rw [mulVec_sub, mulVec_smul, real_image, hz, ht]
    ext
    simp [realGain]
  have we : realMatrix W *ᵥ v = 0 := by
    unfold v
    rw [mulVec_sub, mulVec_smul, real_image, hw, sub_self]
  have ve := combined_kernel_mono (le_sup_right.trans both.le) te we
  unfold v at ve
  rw [mulVec_sub, mulVec_smul, real_image, sub_eq_zero] at ve
  obtain ⟨y, hy, hu, hv⟩ := solve U V hs frame fitsU x (V *ᵥ z) box (real_kernel_mono top.le ht) ve
  have du : U *ᵥ (y - (L : ℤ) • z) = 0 := by
    rw [mulVec_sub, mulVec_smul, hu, int_mono top.le hz, smul_zero, sub_zero]
  have dv : V *ᵥ (y - (L : ℤ) • z) = 0 := by rw [mulVec_sub, mulVec_smul, hv, sub_self]
  have wy := int_combined_kernel_mono (le_sup_right.trans both.ge) du dv
  rw [mulVec_sub, mulVec_smul, sub_eq_zero] at wy
  exact ⟨y, hy, int_mono top.ge hu, wy⟩

end GroupOptimization.GeneralDeltaIP.Gain

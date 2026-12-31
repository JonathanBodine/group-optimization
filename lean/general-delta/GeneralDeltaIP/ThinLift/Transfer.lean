import GeneralDeltaIP.ThinLift.Compress
import GeneralDeltaIP.ThinTransport.Results

/-! # Using a lower-rank solver after changing the equations

An integral preimage at scale L ensures every new gain row has the
required divisibility. Equality of the combined row spaces transfers
the result back without having to invert the change on the gain rows.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Module Cap

def Rounds (a d : ℕ) (ε : ℝ) (L : ℕ) : Prop :=
  ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
    r ≤ a → BoundedStack T W d →
    ∀ (x : Fin N → ℝ) (p : Fin r → ℤ),
      (∀ i, 0 ≤ x i ∧ x i ≤ ε) → realMatrix T *ᵥ x = 0 →
      realMatrix W *ᵥ x = (L : ℝ) • realGain p →
      ∃ y : Fin N → ℤ, (∀ i, y i = 0 ∨ y i = 1) ∧ T *ᵥ y = 0 ∧ W *ᵥ y = (L : ℤ) • p

theorem real_image {N h : ℕ} (A : Matrix (Fin h) (Fin N) ℤ) (z : Fin N → ℤ) :
    realMatrix A *ᵥ realGain z = realGain (A *ᵥ z) :=
  funext fun i ↦ ((Int.castRingHom ℝ).map_mulVec A z i).symm

theorem Rounds.transfer {N h r a d L : ℕ} {ε : ℝ} {T : Matrix (Fin h) (Fin N) ℤ}
    {W : Matrix (Fin r) (Fin N) ℤ} (solve : Rounds a (roundCap a d) ε L)
    (tu : T.IsTotallyUnimodular) (cap : rho (rowSpace T ⊔ rowSpace W) ≤ d)
    (rank : finrank ℚ ↥(rowSpace T ⊔ rowSpace W) - finrank ℚ ↥(rowSpace T) ≤ a)
    (x : Fin N → ℝ) (z : Fin N → ℤ) (box : ∀ i, 0 ≤ x i ∧ x i ≤ ε)
    (ht : realMatrix T *ᵥ x = 0) (hz : T *ᵥ z = 0)
    (hw : realMatrix W *ᵥ x = (L : ℝ) • realGain (W *ᵥ z)) :
    ∃ y : Fin N → ℤ, (∀ i, y i = 0 ∨ y i = 1) ∧ T *ᵥ y = 0 ∧
      W *ᵥ y = (L : ℤ) • (W *ᵥ z) := by
  obtain ⟨t,s,U,V,hs,stack,top,both⟩ := compressedStack T W tu cap rank
  let v := x - (L : ℝ) • realGain z
  have te : realMatrix T *ᵥ v = 0 := by
    unfold v
    rw [mulVec_sub,mulVec_smul,real_image,hz,ht]
    ext
    simp [realGain]
  have we : realMatrix W *ᵥ v = 0 := by
    unfold v
    rw [mulVec_sub,mulVec_smul,real_image,hw,sub_self]
  have ve := combined_kernel_mono (le_sup_right.trans both.le) te we
  unfold v at ve
  rw [mulVec_sub,mulVec_smul,real_image,sub_eq_zero] at ve
  obtain ⟨y,hy,hu,hv⟩ := solve U V hs stack x (V *ᵥ z) box (real_kernel_mono top.le ht) ve
  have tv : T *ᵥ y = 0 := by
    exact int_combined_kernel_mono (top.ge.trans (show rowSpace U ≤ rowSpace U ⊔ rowSpace U from le_sup_left)) hu hu
  have uz := int_combined_kernel_mono (top.le.trans (show rowSpace T ≤ rowSpace T ⊔ rowSpace T from le_sup_left)) hz hz
  have du : U *ᵥ (y - (L : ℤ) • z) = 0 := by rw [mulVec_sub,mulVec_smul,hu,uz,smul_zero,sub_zero]
  have dv : V *ᵥ (y - (L : ℤ) • z) = 0 := by rw [mulVec_sub,mulVec_smul,hv,sub_self]
  have wy := int_combined_kernel_mono (le_sup_right.trans both.ge) du dv
  rw [mulVec_sub,mulVec_smul,sub_eq_zero] at wy
  exact ⟨y,hy,tv,wy⟩

end GroupOptimization.GeneralDeltaIP.Gain

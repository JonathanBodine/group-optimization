import GeneralDeltaChallenges.ClassStep
import GeneralDeltaIP.InteriorStep.Scale

/-!
# Interior replacement and changing the modulus

The joint minor bound suffices to replace a lift by a point strictly
inside its new face. The replacement multiplies the gain by k.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {P Q : Family} {a d C B N h r L J k M : ℕ}
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}

theorem Frame.interior (s : Frame T W d) (hk : 0 < k)
    (x : Fin N → ℝ) (p : Fin r → ℤ) (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1 / (2 * (k : ℝ)))
    (ht : realMatrix T *ᵥ x = 0) (hw : realMatrix W *ᵥ x = (L : ℝ) • realGain p) :
    ∃ (F : Finset (Fin N)) (y : Fin N → ℝ), InFace T F d y ∧
      realMatrix W *ᵥ y = ((k * L : ℕ) : ℝ) • realGain p := by
  obtain ⟨F, y, _, hy, margin, eq⟩ := interior_of_box basicBox s.joint univ x _
    (fun i hi ↦ False.elim (hi (mem_univ i))) hk box (stacked_reading ht hw)
  have pair : realMatrix T *ᵥ y = 0 ∧
      realMatrix W *ᵥ y = ((k * L : ℕ) : ℝ) • realGain p := by
    apply split_reading
    rw [eq]
    funext i
    cases i <;> simp [mul_assoc]
  exact ⟨F, y, ⟨hy, margin, pair.1⟩, pair.2⟩

namespace ClassStep

theorem change_modulus (dvd : L ∣ M) (p : Fin r → ℤ) :
    ∃ q : Fin r → ℤ, (L : ℤ) • q = (M : ℤ) • p ∧
      (L : ℝ) • realGain q = (M : ℝ) • realGain p := by
  obtain ⟨b, rfl⟩ := dvd
  exact ⟨(b : ℤ) • p, by rw [Nat.cast_mul, mul_smul],
    by rw [realGain_scale, Nat.cast_mul, mul_smul]⟩

theorem dilation (hc : 0 < C) {ε : ℝ} (he : 0 < ε) :
    ∃ q : ℕ, 2 ≤ q ∧ 1 / (2 * ((C*q : ℕ) : ℝ)) ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have le : n + 2 ≤ C * (n + 2) := Nat.le_mul_of_pos_left _ hc
  refine ⟨n+2, by omega, ?_⟩
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact (div_le_iff₀ he).mp (hn.le.trans (by exact_mod_cast (by omega : n ≤ 2*(C*(n+2)))))

end ClassStep

end GroupOptimization.GeneralDeltaIP.Gain

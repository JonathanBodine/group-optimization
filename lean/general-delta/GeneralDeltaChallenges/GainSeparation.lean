import GeneralDeltaChallenges.Flexible

/-! # Separating an unattainable gain and normalizing on a symmetric box -/

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Matrix Gain

def GainSeparation : Prop :=
  ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (F S : Finset (Fin N)) (H : ℝ), 0 ≤ H →
    ∀ z : Fin N → ℝ, On F z → realMatrix T *ᵥ z = 0 → (∀ i, |z i| ≤ 1) →
    (¬∃ y : Fin N → ℝ, On S y ∧ Load y H ∧ realMatrix T *ᵥ y = 0 ∧
      realMatrix W *ᵥ y = realMatrix W *ᵥ z) →
    ∃ (f : (Fin r → ℝ) →ₗ[ℝ] ℝ) (v : Fin N → ℝ),
      (On F v ∧ realMatrix T *ᵥ v = 0 ∧ (∀ i, |v i| ≤ 1)) ∧
      f (realMatrix W *ᵥ v) = 1 ∧
      (∀ x : Fin N → ℝ, On F x → realMatrix T *ᵥ x = 0 → (∀ i, |x i| ≤ 1) →
        f (realMatrix W *ᵥ x) ≤ 1) ∧
      (∀ y : Fin N → ℝ, On S y → Load y H → realMatrix T *ᵥ y = 0 →
        f (realMatrix W *ᵥ y) < f (realMatrix W *ᵥ z))

end GroupOptimization.GeneralDeltaIP.Terrain

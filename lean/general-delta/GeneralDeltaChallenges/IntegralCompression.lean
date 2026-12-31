import GeneralDeltaChallenges.Frame

/-! # Exact changes of labels and integer gains after compression -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Module Cap

def IntegralCompression : Prop :=
  ∀ {N h r d : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
    rho (rowSpace T) ≤ d → rho (rowSpace T ⊔ rowSpace W) ≤ d →
    ∃ (t s : ℕ) (U : Matrix (Fin t) (Fin N) ℤ) (V : Matrix (Fin s) (Fin N) ℤ)
      (C : Matrix (Fin r) (Fin s) ℤ),
      s = finrank ℚ ↥(rowSpace T ⊔ rowSpace W) - finrank ℚ ↥(rowSpace T) ∧
      Frame U V d ∧ rowSpace U = rowSpace T ∧
      rowSpace U ⊔ rowSpace V = rowSpace T ⊔ rowSpace W ∧
      (∀ x : Fin N → ℤ, T *ᵥ x = 0 → W *ᵥ x = C *ᵥ (V *ᵥ x)) ∧
      (∀ x : Fin N → ℝ, realMatrix T *ᵥ x = 0 →
        realMatrix W *ᵥ x = realMatrix C *ᵥ (realMatrix V *ᵥ x))

end GroupOptimization.GeneralDeltaIP.Gain

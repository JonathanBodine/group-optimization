import GeneralDeltaChallenges.PartPinning

/-! # Coordinatewise integer rounding in a real kernel -/

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Gain Matrix

def IntegralBox {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) : Prop :=
  ∀ (x : Fin N → ℝ), realMatrix T *ᵥ x = 0 →
    ∃ y : Fin N → ℤ, T *ᵥ y = 0 ∧ ∀ i, ⌊x i⌋ ≤ y i ∧ y i ≤ ⌈x i⌉

def IntegralKernel : Prop :=
  ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ), IntegralBox T ↔ Fits TUFamily T

end GroupOptimization.GeneralDeltaIP.Terrain

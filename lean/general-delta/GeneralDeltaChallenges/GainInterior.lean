import GeneralDeltaChallenges.Flexible

/-! # A uniform margin on the support of a scaled gain lift -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Gain Matrix

def margin (d : ℕ) : ℝ := 1 / (4 * (d.factorial : ℝ))

def GainInterior : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      Gain.Frame T W d → ∀ p x, Leveled T W p δ x →
        ∃ (m : ℝ) (z : Fin N → ℝ), 0 < m ∧ 1 ≤ ε*m ∧ Within z x ∧
          (∀ i, z i = 0 ∨ (2*margin d ≤ z i ∧ z i ≤ 1/2)) ∧
          realMatrix T *ᵥ z = 0 ∧ realMatrix W *ᵥ z = m • realGain p

end GroupOptimization.GeneralDeltaIP.Terrain

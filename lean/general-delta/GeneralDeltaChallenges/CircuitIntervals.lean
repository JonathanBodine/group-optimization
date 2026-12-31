import GeneralDeltaChallenges.LiftBox
import GeneralDeltaChallenges.SingleGain

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Gain Circuits Matrix

def Inside {n : ℕ} (l u x : Fin n → ℝ) : Prop := ∀ i, l i ≤ x i ∧ x i ≤ u i

def CircuitIntervals : Prop :=
  ∀ {n k : ℕ} (M : Matrix (Fin k) (Fin n) ℤ) (b l u : Fin n → ℝ),
    (∀ i, l i ≤ u i) →
    (∀ z, Circuit (null M) z → ∃ x, Inside l u x ∧ realGain z ⬝ᵥ x = realGain z ⬝ᵥ b) →
    ∃ v : Fin k → ℝ, Inside l u (b + (realMatrix M)ᵀ *ᵥ v)

end GroupOptimization.GeneralDeltaIP.Terrain

import GeneralDeltaChallenges.Numbering

/-! # Breaking ties between subsets by their binary digits -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset

def tilt {n : ℕ} (w : Fin n → ℤ) (i : Fin n) : ℤ :=
  2^n * w i + 2^i.val

def PerturbWeights : Prop :=
  ∀ {n : ℕ} (w : Fin n → ℤ) (S T : Finset (Fin n)),
    ((∑ i ∈ S, tilt w i) = (∑ i ∈ T, tilt w i) → S = T) ∧
    ((∑ i ∈ S, w i) < (∑ i ∈ T, w i) → (∑ i ∈ S, tilt w i) < ∑ i ∈ T, tilt w i)

end GroupOptimization.GeneralDeltaIP.Stable

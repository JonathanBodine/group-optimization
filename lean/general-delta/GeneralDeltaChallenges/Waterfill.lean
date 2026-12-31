import GeneralDeltaChallenges.GainHull

/-! # Monotone allocation of literal heights to patches -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset

def Waterfill : Prop :=
  ∀ {ι : Type} [Fintype ι] {V : Type} (h : V → ℝ) (score : V → ι → ℝ) (δ t : ℝ),
    0 ≤ t → 2 * Fintype.card ι * t < δ →
    (∀ v, 0 ≤ h v) → (∀ v, ∃ i, h v ≤ score v i) →
    ∃ share : V → ι → ℝ, (∀ v i, 0 ≤ share v i) ∧
      (∀ v, ∑ i, share v i = h v) ∧
      (∀ v i, 0 < share v i → 0 < score v i) ∧
      ∀ v w, h v + δ ≤ h w → (∀ i, |score v i - score w i| ≤ t) →
        ∀ i, share v i ≤ share w i

end GroupOptimization.GeneralDeltaIP.Gain

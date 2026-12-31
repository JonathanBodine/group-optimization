import GeneralDeltaChallenges.GainHull

/-!
# A single superlevel set for a weighted sum

Only positive superlevel sets are used. The empty set is allowed.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset
open scoped Classical

def LayerCake : Prop :=
  ∀ {V : Type} [Fintype V] (h c : V → ℝ) (H : ℝ),
    0 ≤ H → (∀ v, 0 ≤ h v ∧ h v ≤ H) →
    ∃ t : ℝ, 0 < t ∧ ∑ v, c v * h v ≤ H * ∑ v ∈ univ.filter (fun v ↦ t ≤ h v), c v

end GroupOptimization.GeneralDeltaIP.Gain

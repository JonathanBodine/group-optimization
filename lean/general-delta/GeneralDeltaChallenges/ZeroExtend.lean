import GeneralDeltaChallenges.Sum
import GeneralDeltaChallenges.Regularity

/-! # Zero extension to the original ground set -/

namespace GroupOptimization.GeneralDeltaIP.Binary

/-- Keep the given words on the shore and set every other entry to zero. -/
def padded {ι : Type} (S : Set ι) (U : Submodule ℚ (S → ℚ)) := cutSum S U ⊥

/-- Both parameters of a shore are unchanged by extension by zero. -/
def Padded : Prop :=
  ∀ {ι : Type} [Fintype ι] (S : Set ι) [Fintype S] (U : Submodule ℚ (S → ℚ)),
    Cap.rho (padded S U) = Cap.rho U ∧ d₂ (padded S U) = d₂ U

end GroupOptimization.GeneralDeltaIP.Binary

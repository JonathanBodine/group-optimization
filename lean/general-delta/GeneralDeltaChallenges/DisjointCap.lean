import GeneralDeltaChallenges.Sum
import GeneralDeltaChallenges.Cap

/-! # The normalized minor cap of a sum on disjoint coordinates -/

namespace GroupOptimization.GeneralDeltaIP.Cap

def DisjointCap : Prop :=
  ∀ {ι : Type} [Fintype ι] (S : Set ι) [Fintype S] [Fintype ↥(Sᶜ : Set ι)]
    (U : Submodule ℚ (S → ℚ)) (V : Submodule ℚ (↥(Sᶜ : Set ι) → ℚ)),
    rho (Binary.cutSum S U V) = rho U * rho V

end GroupOptimization.GeneralDeltaIP.Cap

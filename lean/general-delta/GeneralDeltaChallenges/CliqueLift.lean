import GeneralDeltaChallenges.Clique
import GeneralDeltaChallenges.OddChart

/-! # Realizing a prescribed binary minor at the same cap bound -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

/-- The rational lift may alter the operations on labels that are discarded. -/
def LiftMinor : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (L : Submodule ℚ (ι → ℚ))
    (V : Submodule (ZMod 2) (κ → ZMod 2)), HasMinor (modTwo L) V →
    ∃ M : Submodule ℚ (κ → ℚ), rho M ≤ rho L ∧ modTwo M = V

end GroupOptimization.GeneralDeltaIP.Clique

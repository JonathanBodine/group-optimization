import GeneralDeltaChallenges.Cost
import GeneralDeltaChallenges.Packing

/-! # Stability of triangular and fully cross-disjoint list lengths

The common-label estimates from d5d55a08595b44fd. The inequalities are
oriented, with universal quantification giving both directions. The
regular cost is the minimum sum of the two intersection codimensions.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Triangular

open Binary

def LipschitzBounds : Prop :=
  ∀ {ι : Type} [Fintype ι] (U W : Submodule (ZMod 2) (ι → ZMod 2)),
    tau U ≤ tau W + codimSum U W ∧
    sigma U ≤ sigma W + codimSum U W ∧
    sigma (dual U) = sigma U ∧
    tau U ≤ regularCost U ∧ sigma U ≤ regularCost U ∧
    tau U ≤ 2 * regularDistance U ∧ sigma U ≤ 2 * regularDistance U

end GroupOptimization.GeneralDeltaIP.Triangular

import GeneralDeltaChallenges.Minors
import GeneralDeltaChallenges.Replication

/-! # Represented minors up to a bijection of the remaining coordinates -/

namespace GroupOptimization.GeneralDeltaIP

/-- Each minor operation uses the original coordinate subtypes. The last
bijection lets the target use its own labels, such as the edges of a grid. -/
def HasMinor {K ι κ : Type} [Field K] (U : Submodule K (ι → K))
    (V : Submodule K (κ → K)) : Prop :=
  ∃ (η : Type) (W : Submodule K (η → K)), Minor U W ∧ ∃ e : κ ≃ η, Replication.copies W e = V

end GroupOptimization.GeneralDeltaIP

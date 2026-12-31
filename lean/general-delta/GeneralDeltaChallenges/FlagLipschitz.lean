import GeneralDeltaChallenges.Flags
import GeneralDeltaChallenges.Cost

/-! # Stability of flag nonregularity under changes of the space -/

namespace GroupOptimization.GeneralDeltaIP.Flag

/-- The sum of the codimensions bounds the change in the maximum number
of nonregular layers. Exchanging the spaces gives the other direction. -/
def Lipschitz : Prop :=
  ∀ {ι : Type} [Fintype ι] (U V : Submodule (ZMod 2) (ι → ZMod 2)),
    nonregularity U ≤ nonregularity V + Binary.codimSum U V

end GroupOptimization.GeneralDeltaIP.Flag

import GeneralDeltaChallenges.Flags

/-! # Invariance of flag nonregularity under duality

The complementary reversed flag exchanges restriction and contraction,
as in the structural reduction of 1c29a409301fa7a7.
-/

namespace GroupOptimization.GeneralDeltaIP.Flag

def Dual : Prop :=
  ∀ {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)),
    nonregularity (Binary.dual U) = nonregularity U

end GroupOptimization.GeneralDeltaIP.Flag

import GeneralDeltaChallenges.Flags

/-! # Concatenating flags across a cut -/

namespace GroupOptimization.GeneralDeltaIP.Flag

def Concat : Prop :=
  ∀ {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)) (S : Set ι),
    nonregularity (Binary.project U S) + nonregularity (Binary.sectionSpace U Sᶜ) ≤
      nonregularity U

end GroupOptimization.GeneralDeltaIP.Flag

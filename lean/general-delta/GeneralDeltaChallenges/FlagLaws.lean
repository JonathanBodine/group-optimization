import GeneralDeltaChallenges.Flags
import GeneralDeltaChallenges.Minors

/-! # Vanishing, minor monotonicity and distance lower bounds for flags -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flag

open Finset Matrix Module Binary
open scoped Classical

def Vanishing : Prop :=
  ∀ {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)),
    nonregularity U = 0 ↔ Regular U

def Monotonicity : Prop :=
  ∀ {ι κ : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2))
    (V : Submodule (ZMod 2) (κ → ZMod 2)), Minor U V → nonregularity V ≤ nonregularity U

def LowerBound : Prop :=
  ∀ {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)),
    nonregularity U ≤ 2 * regularDistance U

end GroupOptimization.GeneralDeltaIP.Flag

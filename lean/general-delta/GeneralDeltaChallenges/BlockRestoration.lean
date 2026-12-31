import GeneralDeltaChallenges.BlockGood
import GeneralDeltaChallenges.BlockOne
import GeneralDeltaChallenges.BlockDetach

/-! # The order-one step of binary restoration -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Block

open Finset Matrix Module Binary Function
open scoped Classical

def Quantitative : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (p : ι → C) (I : Set ι), Partition B (Flag.Small B) 1 p →
    Pivots B p I → regularDistance B ≤ 2 * 2 ^ (Flag.nonregularity B + 1) +
      4 * regularDistance (center B I)

def InternalReduction : Prop := Flag.RestoreTwo → Flag.InternalBound

end GroupOptimization.GeneralDeltaIP.Block

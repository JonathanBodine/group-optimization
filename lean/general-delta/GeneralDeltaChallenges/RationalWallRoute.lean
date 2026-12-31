import GeneralDeltaChallenges.RationalWallStart
import GeneralDeltaChallenges.WallSequence

/-! # The challenge via local displays, two compressions and pricing -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RationalWall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Wall

def Route : Prop :=
  ∀ P : Pattern, First (@P) → Finish (@P) → Pricing.Remaining → GeneralDelta

end GroupOptimization.GeneralDeltaIP.RationalWall

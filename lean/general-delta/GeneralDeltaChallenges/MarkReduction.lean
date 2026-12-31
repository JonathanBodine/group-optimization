import GeneralDeltaChallenges.MarkCount
import GeneralDeltaChallenges.CellComparison

/-! # Reducing the internal minor test to the regular exterior problem -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

def Internal : Prop := Exteriors → Flag.InternalBound

def DistanceStep : Prop :=
  Clique.Covers → Exteriors → Clique.Excluded → BoundedDistance

end GroupOptimization.GeneralDeltaIP.Mark

import GeneralDeltaIP.WallRoute.Basic
import GeneralDeltaIP.WallSequence.Results
import GeneralDeltaIP.CliqueRecover.Results

/-! # The main challenge from either formulation of the remaining wall step -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem crossingDistance : CrossingDistance :=
  fun step ↦ Clique.lastCase (exclusion step)

theorem crossingRoute : CrossingRoute :=
  fun step ↦ excludedRoute (exclusion step)

theorem patternRoute : PatternRoute := by
  intro P first second
  exact crossingRoute (combine (@P) ((thresholds (@P)).mpr first) second)

end GroupOptimization.GeneralDeltaIP.Wall

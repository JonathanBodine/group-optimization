import GeneralDeltaChallenges.BaseFactors
import GeneralDeltaIP.HeightScheme.Results
import GeneralDeltaIP.FactorCases.Results

/-! # The two remaining algorithms enter separately -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.GeneralDeltaIP.Flow
open PortLinks Shore
open scoped Classical

theorem fromFactors : FromFactors :=
  fun flow potential ↦ Terrain.solverReduction (factorCases flow potential)

end GroupOptimization.GeneralDeltaIP.Terminals

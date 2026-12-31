import GeneralDeltaIP.CliqueCleanRegion.Assembly
import GeneralDeltaIP.CliqueEliminate.Assembly
import GeneralDeltaIP.CliqueThrough.Results

/-! # The retained region has no nonzero through gain after folding -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem eliminateThrough : EliminateThrough :=
  eliminateThrough_of_exclusion throughExclusion stableThrough

theorem cleanRegion : CleanRegion := cleanRegion_of_eliminate eliminateThrough

end GroupOptimization.GeneralDeltaIP.Clique

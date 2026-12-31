import GeneralDeltaIP.CliqueRepair.Results
import GeneralDeltaIP.GroupReduce.Results
import GeneralDeltaIP.CliqueClean.Results

/-! # The remaining enlargement problem for clique repair -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem restriction : Restriction :=
  fun full ↦ repair_of_enlarge cleanBound (Relations.reduction full)

end GroupOptimization.GeneralDeltaIP.Clique

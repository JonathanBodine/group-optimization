import GeneralDeltaIP.TerminalDecompose.Results
import GeneralDeltaChallenges.TerminalRoute
import GeneralDeltaIP.CliqueParents.Results

/-! # The remaining inputs to the large-clique model -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

theorem route : Route := fun core ↦ parentRoute (decompose core)

end GroupOptimization.GeneralDeltaIP.Terminal

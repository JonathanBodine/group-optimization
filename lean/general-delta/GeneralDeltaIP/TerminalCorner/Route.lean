import GeneralDeltaIP.TerminalCorner.Results
import GeneralDeltaChallenges.TerminalRemaining
import GeneralDeltaIP.TerminalInduction.Results
import GeneralDeltaIP.TerminalDecompose.Route
import GeneralDeltaIP.TerminalTranslate.Results

/-! # From large sides to the modular-clique input of parent recovery -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

theorem remaining : Remaining := fun large ↦ induction large smallSides

theorem largeRoute : LargeRoute := fun large ↦ route (translate (remaining large))

end GroupOptimization.GeneralDeltaIP.Terminal

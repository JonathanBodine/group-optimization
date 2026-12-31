import GeneralDeltaIP.TerminalResult.Core
import GeneralDeltaIP.TerminalTrim.Results

/-! # Representation onto the entire even space (109c321523cfdbd6, part 1) -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

theorem represent : Represent := represent_of_trim trimDrawing

end GroupOptimization.GeneralDeltaIP.Terminal

import GeneralDeltaIP.SignalLine.Results
import GeneralDeltaIP.SignalParity.Results
import GeneralDeltaIP.SignalSplit.Results

/-! # A least failure with an even number of lists uses all of them -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

theorem singleCopies : SingleCopies := singleCopies_of_split splitCopy

theorem listObstruction : ListObstruction := obstruction_of_single singleCopies

end GroupOptimization.GeneralDeltaIP.Relations

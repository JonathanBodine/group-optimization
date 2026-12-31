import GeneralDeltaIP.MarkBound.Results
import GeneralDeltaChallenges.MarkReduction
import GeneralDeltaIP.WingRebuild.Results
import GeneralDeltaIP.BlockRestoration.Results
import GeneralDeltaIP.CellComparison.Results

/-! # The internal minor argument and the cell comparison -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

theorem internal : Internal :=
  fun ext ↦ Block.internalReduction (viaMarks (bounded ext))

theorem distanceStep : DistanceStep :=
  fun covers ext ↦ Pair.cellReduction covers (internal ext)

end GroupOptimization.GeneralDeltaIP.Mark

import GeneralDeltaIP.GridPorts.Results
import GeneralDeltaIP.GridWhole.Results
import GeneralDeltaIP.GridReduction.Results

/-! # The binary grid theorem and its saturated rational specialization -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem linkedBound : LinkedBound := linkedBound_of_obstruction noCircuitFamily

theorem binaryGrid : BinaryGrid := linkedReduction linkedBound

theorem excludedBound : ExcludedBound := rationalReduction linkedBound

end GroupOptimization.GeneralDeltaIP.Grid

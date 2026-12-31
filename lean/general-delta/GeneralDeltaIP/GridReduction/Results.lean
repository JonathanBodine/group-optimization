import GeneralDeltaIP.GridReduction.Basic
import GeneralDeltaIP.GridDual.Results
import GeneralDeltaIP.GridOpp.Results

/-! # Only the linked-set bound remains in the grid argument -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem bothPolarities : BothPolarities := bothPolarities_of_dual dualGrid

theorem linkedReduction : LinkedReduction := linkedReduction_of_both bothPolarities

theorem rationalReduction : RationalReduction := fun h ↦ rational_of_binary (linkedReduction h)

end GroupOptimization.GeneralDeltaIP.Grid

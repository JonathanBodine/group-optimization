import GeneralDeltaIP.GridWhole.Basic
import GeneralDeltaIP.GridPathGrid.Results
import GeneralDeltaIP.GridLongPath.Results
import GeneralDeltaIP.GridPass.Results

/-! # Contracting a prescribed number of whole strands -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem wholeStrands : WholeStrands := wholeStrands_of_path longPath pathGrid

theorem selectionStep : SelectionStep := selectionStep_of_whole wholeStrands

theorem firstPass : FirstPass := firstPass_of_step selectionStep

theorem secondPass : SecondPass := secondPass_of_step selectionStep

theorem linkedBound_of_obstruction (obstruction : NoCircuitFamily) : LinkedBound :=
  circuitReduction wholeStrands obstruction

end GroupOptimization.GeneralDeltaIP.Grid

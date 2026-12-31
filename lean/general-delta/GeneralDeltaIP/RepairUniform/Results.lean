import GeneralDeltaIP.RepairTable.Results
import GeneralDeltaIP.RepairKernels.Results
import GeneralDeltaIP.RepairPinned.Results
import GeneralDeltaIP.RepairGeneric.Results

/-! # From individual table edits to a simultaneous relation repair -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem boundPinned : BoundPinned := boundPinned_of_witness witnessBound

theorem zeroLimit : ZeroLimit := zeroLimit_of_bound boundPinned

theorem pinnedRepair : PinnedRepair := pinnedRepair_of_limit boundPinned

theorem generalRepair : GeneralRepair := generalRepair_of_even pinnedRepair

theorem tableBound : TableBound := by
  intro E M _ _ T k faithful cost
  exact boundPinned T k (tablePinned T k faithful cost)

theorem tableRepair : TableRepair := by
  intro E M _ _ T k faithful even cost
  exact pinnedRepair T k even (tablePinned T k faithful cost)

end GroupOptimization.GeneralDeltaIP.PairRepair

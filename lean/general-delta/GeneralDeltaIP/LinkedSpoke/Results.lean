import GeneralDeltaIP.LinkedSpoke.Basic
import GeneralDeltaIP.LinkedRead.Results
import GeneralDeltaIP.LinkedPad.Results

/-! # A uniform vertex repair for a linked spoked grid -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.LinkedTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem spokeTables : SpokeTables := spokeTablesOf observeTest padTest restore

theorem spokeRepair : SpokeRepair := spokeRepairOf spokeTables

end GroupOptimization.GeneralDeltaIP.LinkedTest

import GeneralDeltaIP.LinkedDisk.Basic
import GeneralDeltaIP.LinkedRead.Results
import GeneralDeltaIP.LinkedBoundary.Results
import GeneralDeltaIP.LinkedShort.Results

/-! # Bounding the cost of a disk exterior by sampled squares -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.LinkedTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem edgeTest : EdgeTest := edgeTestOf traceBoundary

theorem testSamples : TestSamples := testSamplesOf observeTest edgeTest

theorem diskTables : DiskTables := diskTablesOf testSamples

theorem diskRepair : DiskRepair := diskRepairOf diskTables short

end GroupOptimization.GeneralDeltaIP.LinkedTest

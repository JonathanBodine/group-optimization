import GeneralDeltaIP.OddPathPacking.Results
import GeneralDeltaIP.SignedLift.Results

/-! # The signed path alternative for all terminal sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signed

open Finset Function
open scoped Classical

theorem packing : Packing := packing_of_ports Flow.oddPathPacking

end GroupOptimization.GeneralDeltaIP.Signed

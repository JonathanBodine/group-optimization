import GeneralDeltaIP.ActualRepair.Build
import GeneralDeltaIP.ActualCap.Results
import GeneralDeltaIP.ActualRank.Results

/-! # Repair on actual vertices with a bound independent of the relation count -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Actual

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading
open scoped Classical

theorem repair : Repair := build preserve signedCap

end GroupOptimization.GeneralDeltaIP.Actual

import GeneralDeltaIP.RingsRinged.Basic
import GeneralDeltaIP.RingsStrip.Results
import GeneralDeltaIP.RingsStay.Results
import GeneralDeltaIP.RingsAcross.Results
import GeneralDeltaIP.RingsBarrier.Results

/-! # Producing both disk tests from nested rings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rings

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem ringed : Rings.Ringed := ringedOf openStrip stay keepRow across upward tested

end GroupOptimization.GeneralDeltaIP.Rings

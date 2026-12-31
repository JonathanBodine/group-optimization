import GeneralDeltaIP.JourneyChoose.Results
import GeneralDeltaIP.JourneyNest.Results
import GeneralDeltaIP.JourneyReturn.Results
import GeneralDeltaIP.JourneyOrder.Results

/-! # Ordered crossings of a selected family of rings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Journey

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem paid : Paid := paidOf rising

theorem back : Return := returnOf paid rising

theorem ordered : Ordered := orderedOf choose count back

end GroupOptimization.GeneralDeltaIP.Journey

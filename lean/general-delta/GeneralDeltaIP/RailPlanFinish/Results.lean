import GeneralDeltaIP.RailPlanOne.Results
import GeneralDeltaIP.RailPlanTwo.Results
import GeneralDeltaIP.RailPlanThree.Results
import GeneralDeltaIP.RailPlanAlternate.Results
import GeneralDeltaIP.RailPlanTarget.Results
import GeneralDeltaIP.RailPlanTies.Results
import GeneralDeltaIP.RailPlanSettings.Results
import GeneralDeltaIP.RailPlanTwice.Results
import GeneralDeltaIP.RailPlanFinish.Basic

/-! # Both local constructions on a group of four -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RailPlan

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem top : Top := topOf one two three

theorem target : Target := targetOf alternate

theorem equal : Equal := equalOf target ties

theorem bottom : Bottom := bottomOf settingExists equal unequal

end GroupOptimization.GeneralDeltaIP.RailPlan

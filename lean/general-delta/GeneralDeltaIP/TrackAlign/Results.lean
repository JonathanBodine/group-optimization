import GeneralDeltaIP.TrackAlign.Basic
import GeneralDeltaIP.TrackSquare.Results
import GeneralDeltaIP.TrackOrient.Basic
import GeneralDeltaIP.TrackSteps.Results

/-! # Bounded cuts suffice for two threshold orders -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem orient : Orient := orient_of_thin thin findPair

theorem align : Align := align_of_ladders orient reverseAxis ladder noLadder

end GroupOptimization.GeneralDeltaIP.Track

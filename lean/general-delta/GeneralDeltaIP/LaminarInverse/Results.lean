import GeneralDeltaIP.LaminarInverse.Basic
import GeneralDeltaIP.LaminarStair.Results
import GeneralDeltaIP.LaminarUpper.Results

/-! # Bounded repair forces a laminar approximation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem stairBound : StairBound := stairBound_of_window stairThree stairRank eraseUpper

theorem reverseLaminar : ReverseLaminar := reverseLaminar_of_stair stairBound

end GroupOptimization.GeneralDeltaIP.Laminar

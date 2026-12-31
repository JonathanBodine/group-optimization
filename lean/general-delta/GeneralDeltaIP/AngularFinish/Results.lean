import GeneralDeltaIP.AngularAvoid.Results
import GeneralDeltaIP.AngularConnect.Results
import GeneralDeltaIP.AngularSeparate.Results
import GeneralDeltaIP.AngularTube.Results

/-! # A rooted cylinder from finite annulus data -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Angular

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem separate : Separate := separateOf avoid propagate distinct

theorem connect : Connect := connectOf distinct avoid separate

theorem tube : Tube := tubeOf connect

theorem disk : Disk := diskOf tube

end GroupOptimization.GeneralDeltaIP.Angular

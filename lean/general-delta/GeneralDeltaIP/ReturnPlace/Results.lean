import GeneralDeltaIP.ReturnPlace.Basic
import GeneralDeltaIP.ReturnStrip.Results
import GeneralDeltaIP.ExteriorRoute.Results

/-! # Reducing the wide cut to geometry alone -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ReturnTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem locate : Locate := locateOf stripTests

theorem toMain : Main := fun place ↦ Exterior.toMain (locate place)

end GroupOptimization.GeneralDeltaIP.ReturnTest

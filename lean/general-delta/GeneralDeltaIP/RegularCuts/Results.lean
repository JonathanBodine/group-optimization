import GeneralDeltaIP.RegularDisplay.Results
import GeneralDeltaIP.RegularPredict.Results
import GeneralDeltaIP.RegularFlood.Results
import GeneralDeltaIP.RegularFloodCode.Results
import GeneralDeltaIP.RegularClosedList.Results

/-! # Searching small separations with prescribed inside labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

theorem closedList : ClosedList := closedList_of predict_ok flood_ok predictCode floodCode

theorem cutList : CutList := by
  intro m h Ω E r n A arg
  exact closedList m h (B := fun i ↦ boundary (A i)) (boundaryCode arg)
    (fun i ↦ (display (A i)).1)

end GroupOptimization.GeneralDeltaIP.RecoverRegular

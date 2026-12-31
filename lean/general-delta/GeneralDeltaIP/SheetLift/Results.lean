import GeneralDeltaIP.SheetLift.Choices
import GeneralDeltaIP.ModelPins.Results
import GeneralDeltaIP.ModelSupport.Results
import GeneralDeltaIP.ClassStep.Results

/-! # From a regular block and padded literal sheets to small lifts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module Cap
open scoped Classical

theorem sheetLift : SheetLift := by
  intro P Q a d hd closed split low cover
  exact classInduction P Q a d hd closed split low fun r _ ↦
    cover.choices modelSupport modelPins hd r

end GroupOptimization.GeneralDeltaIP.Gain

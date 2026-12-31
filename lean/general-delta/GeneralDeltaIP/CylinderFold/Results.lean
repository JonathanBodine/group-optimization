import GeneralDeltaIP.CylinderFold.Basic
import GeneralDeltaIP.CylinderFace.Results
import GeneralDeltaIP.CylinderLayer.Results
import GeneralDeltaIP.CylinderGrid.Results
import GeneralDeltaIP.CylinderModel.Results

/-! # A square of side m+1 from a cylinder of circumference 4(m+1) -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Cylinder

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem folded : Folded := foldedOf aroundStep belongs spanEq coincide allSlots

theorem gridLinks : GridLinks := gridLinksOf aroundStep inward belongs

theorem shellModel : ShellModel := shellModelOf gridLinks folded

end GroupOptimization.GeneralDeltaIP.Cylinder

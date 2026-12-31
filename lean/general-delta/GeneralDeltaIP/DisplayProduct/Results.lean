import GeneralDeltaIP.DisplayProduct.Recursion
import GeneralDeltaIP.DisplayChildren.Results
import GeneralDeltaIP.DisplaySingle.Results
import GeneralDeltaIP.DisplayRoot.Results

/-! # Uniform reduction to a product of clean centers -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open Finset Matrix Module Function
open Binary Saturation Cap
open scoped Classical

theorem planCode : PlanCode := planOfSteps single children

theorem prepare : Prepare := fun D a ↦ prepareFromPlan D a (planCode _ _ le_rfl)

end GroupOptimization.GeneralDeltaIP.DisplayTree

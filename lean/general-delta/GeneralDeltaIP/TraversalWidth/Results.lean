import GeneralDeltaIP.TraversalSide.Results
import GeneralDeltaIP.TraversalZero.Results
import GeneralDeltaIP.TraversalOrder.Results

/-! # Many disjoint connected levels and transversals force large linear width -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Traversal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem zeroStep : ZeroStep := zeroStep_of_compare cleanTwo compareOn

theorem sideChange : SideChange := sideChange_of_zero zeroStep

theorem wide : Wide := wide_of_step oneCut eitherSide sideChange

theorem traversals : Traversals := traversals_of_wide wide

end GroupOptimization.GeneralDeltaIP.Traversal

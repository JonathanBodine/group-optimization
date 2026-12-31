import GeneralDeltaIP.GridPass.Reduction
import GeneralDeltaIP.GridFirstPass.Results
import GeneralDeltaIP.GridSecondPass.Results

/-! # Only whole-strand contraction and the circuit obstruction remain -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem passReduction : PassReduction := fun whole ↦
  ⟨firstPass_of_step (selectionStep_of_whole whole),
   secondPass_of_step (selectionStep_of_whole whole)⟩

theorem circuitReduction : CircuitReduction := circuitReduction_of_pass passReduction

end GroupOptimization.GeneralDeltaIP.Grid

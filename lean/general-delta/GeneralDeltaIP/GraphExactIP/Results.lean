import GeneralDeltaIP.GraphRecoverIP.Results
import GeneralDeltaIP.GraphExact.Results
import GeneralDeltaIP.Program.Basic

/-! # An IP solver for graphic saturated binary reductions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverGraph

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

theorem graphicIP : GraphicIP := by
  intro D pos
  exact (nearIP 0 0 exactRecovery D pos).restrict fun _ h ↦ ⟨h.1,near_zero.mpr h.2⟩

end GroupOptimization.GeneralDeltaIP.RecoverGraph

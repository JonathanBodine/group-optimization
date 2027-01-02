import GroupOptimization.DeltaModularIP.Shared.PathClass.Batch
import GroupOptimization.DeltaModularIP.Shared.PathPlacement.PathSupply

/-! # Finding the unknown graph and solving the integer program -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverGraph

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Gain.Reading Saturation
open scoped Classical

theorem recovery : Recovery := PathClass.budget PathPlacement.program

end GroupOptimization.DeltaModularIP.Shared.RecoverGraph

end

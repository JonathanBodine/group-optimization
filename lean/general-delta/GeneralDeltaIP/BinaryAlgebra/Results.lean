import GeneralDeltaIP.BinaryDual.Results
import GeneralDeltaIP.BinaryDualCode.Results
import GeneralDeltaIP.BinaryAdvance.Results
import GeneralDeltaIP.BinarySweep.Results

/-! # Exact binary coordinates and orthogonal complements -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.BinaryCode

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

theorem dual : Dual := dual_of sweep

theorem basisResult : BasisResult := basisResult_of sweep

theorem dualCode : DualCode := dualCode_of tableCode

theorem basisCode : BasisCode := basisCode_of tableCode basisResult

end GroupOptimization.GeneralDeltaIP.BinaryCode

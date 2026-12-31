import GeneralDeltaIP.PathAfterSlots.Results
import GeneralDeltaIP.PathSlots.Results

/-! # Constructing path matrices with all required group differences -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathPlacement

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode
open scoped Classical

theorem program : Program := afterSlots PathSlots.program

end GroupOptimization.GeneralDeltaIP.PathPlacement

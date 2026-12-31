import GeneralDeltaIP.PathOptions.Results
import GeneralDeltaIP.PathSupply.Results
import GeneralDeltaIP.PathPaint.Results
import GeneralDeltaIP.PathPaintCode.Results
import GeneralDeltaIP.PathTestsCode.Results

/-! # Reducing path placement to two trials per row with shared marks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathPlacement

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode
open scoped Classical

theorem supply : Supply := supply_of options
theorem assemble : Assemble := assemble_of cells
theorem testsCode : TestsCode := testsCode_of cellsCode

end GroupOptimization.GeneralDeltaIP.PathPlacement

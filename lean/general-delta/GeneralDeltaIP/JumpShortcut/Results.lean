import GeneralDeltaIP.JumpShortcut.Basic
import GeneralDeltaIP.JumpRestore.Results

/-! # Bounding arbitrary parallel families by excluding a jump path -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Jump

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem longPath : LongPath := longPath_of_restore thirds simpleSubpath restore

theorem boundedFamily : BoundedFamily := boundedFamily_of_path longPath

end GroupOptimization.GeneralDeltaIP.Jump

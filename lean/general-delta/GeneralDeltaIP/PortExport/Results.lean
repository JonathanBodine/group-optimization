import GeneralDeltaIP.PortExport.Global
import GeneralDeltaIP.PortExport.Local
import GeneralDeltaIP.PortPrivate.Results
import GeneralDeltaIP.PortMultiple.Results

/-! # The image of a primitive circuit is zero or a signed named column -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

theorem localExport : Export := exportOf integralTU across circuitAtom

theorem exportGlobal : ExportGlobal := exportGlobalOf isolated localExport

end GroupOptimization.GeneralDeltaIP.PortMinor

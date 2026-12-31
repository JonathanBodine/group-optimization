import GeneralDeltaIP.PortStack.Proofs
import GeneralDeltaIP.PortPanel.Results
import GeneralDeltaIP.PortPanelCode.Results
import GeneralDeltaIP.PortSolid.Results

/-! # A strongly polynomial lift from explicit private matrices and integral readers -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMap

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation
open scoped Classical

theorem conclude : Conclude := concludeOf forward backward solid

theorem panelProgram : PanelProgram := panelProgramOf forward conclude panelCode

end GroupOptimization.GeneralDeltaIP.PortMap

import GeneralDeltaIP.ExportPin.Reduction
import GeneralDeltaIP.ExportRegular.Results

/-! # Regularity after pinning a bounded signed row sum -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

theorem exportPin : ExportPin := pin_export exportRegular

end GroupOptimization.GeneralDeltaIP.Flow

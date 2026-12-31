import GeneralDeltaIP.RegularTerminal.Results
import GeneralDeltaIP.RegularIncidence.Results

/-! # Handling a graphic or cographic comparison at a fixed budget -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

theorem terminal_ok : Terminal := terminal_of incidence_ok incidenceCode dualCost

end GroupOptimization.GeneralDeltaIP.RecoverRegular

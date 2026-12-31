import GeneralDeltaIP.PortLinks.Place
import GeneralDeltaIP.PortNumber.Results
import GeneralDeltaIP.PortRepresent.Results

/-! # Signed substitutions give the required private-block representation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortLinks

open Finset Matrix Module Function
open GroupOptimization.GeneralDeltaIP.Flow Gain.Reading
open scoped Classical

theorem represent : Represent := representOf realize number

end GroupOptimization.GeneralDeltaIP.PortLinks

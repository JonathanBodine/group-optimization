import GeneralDeltaIP.CliqueRepair.Restriction
import GeneralDeltaIP.GroupOpen.Enlarge

/-! # Repair of a clique restriction with arbitrary physical pins -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem repair : Repair := restriction Relations.fullEnlarge

end GroupOptimization.GeneralDeltaIP.Clique

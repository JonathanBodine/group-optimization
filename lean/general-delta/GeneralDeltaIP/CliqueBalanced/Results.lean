import GeneralDeltaIP.CliqueBalanced.Assembly
import GeneralDeltaIP.CliqueChooseRegion.Results

/-! # Simultaneous balance on a prescribed number of pin classes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem balancedRegion : BalancedRegion := balancedRegion_of_selection chooseRegion

end GroupOptimization.GeneralDeltaIP.Clique

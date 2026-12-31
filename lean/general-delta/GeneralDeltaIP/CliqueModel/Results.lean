import GeneralDeltaIP.CliqueModel.Basic
import GeneralDeltaIP.CliquePinClasses.Results
import GeneralDeltaIP.CliqueEdgeWords.Results
import GeneralDeltaIP.CliqueIdentify.Results

/-! # A model with one connected class per named vertex -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem pinModel : PinModel := pinModel_of_edges identifyClique edgeWords pinClasses

end GroupOptimization.GeneralDeltaIP.Clique

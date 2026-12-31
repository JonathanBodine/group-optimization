import GeneralDeltaChallenges.RelationReduced
import GeneralDeltaChallenges.CliqueClean

/-! # Removing inactive marks and physical projection kernels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

def ActiveReduction : Prop := ActiveEnlarge → FaithfulEnlarge

def Reduction : Prop := FullEnlarge → Enlarge

end GroupOptimization.GeneralDeltaIP.Relations

namespace GroupOptimization.GeneralDeltaIP.Clique

def Restriction : Prop := Relations.FullEnlarge → Repair

end GroupOptimization.GeneralDeltaIP.Clique

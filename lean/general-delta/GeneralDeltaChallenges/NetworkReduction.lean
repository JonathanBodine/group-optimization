import GeneralDeltaChallenges.Network

/-! # The remaining geometric step in physical feedback -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

def NetworkReduction : Prop := MeshNetwork → NoBoard

def MeshFeedback : Prop := MeshNetwork → PhysicalFeedback

end GroupOptimization.GeneralDeltaIP.Flow

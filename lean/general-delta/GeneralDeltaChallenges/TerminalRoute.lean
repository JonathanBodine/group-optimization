import GeneralDeltaChallenges.TerminalStage

/-! # Separating graphic realization from the recovery of a parent partition -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

def Route : Prop := GraphicCore → Clique.Recover → Clique.Covers

end GroupOptimization.GeneralDeltaIP.Terminal

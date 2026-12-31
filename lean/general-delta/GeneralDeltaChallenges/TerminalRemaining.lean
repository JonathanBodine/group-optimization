import GeneralDeltaChallenges.TerminalInduction
import GeneralDeltaChallenges.TerminalRoute

/-! # The remaining inductive case for the modular-clique argument -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

def Remaining : Prop := LargeSide → Ambient

def LargeRoute : Prop := LargeSide → Clique.Recover → Clique.Covers

end GroupOptimization.GeneralDeltaIP.Terminal

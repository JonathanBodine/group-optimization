import GeneralDeltaChallenges.TerminalAssign

/-! # Expanding a contracted arc in a parity assignment -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

def Unfuse : Prop :=
  ∀ {V : Type} [Fintype V] (U : Set V) (N : V → Set V) (T J : Set V) (z : Bits V) (u v : V) (g : V → V),
    Board U T J N z → u ∈ U → v ∈ N u → u ≠ v →
    Placed (U \ {u}) T J (Fuse N u v) (collapse (shift u v) z) g →
    Placed U T J N z (g ∘ shift u v)

end GroupOptimization.GeneralDeltaIP.Terminal

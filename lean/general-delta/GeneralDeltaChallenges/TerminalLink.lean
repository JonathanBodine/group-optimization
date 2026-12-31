import GeneralDeltaChallenges.TerminalAmbient

/-! # Linking a column interface to a specified subspace -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

def Link : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    (S : Set K) (A Q : Submodule (ZMod 2) K), A ≤ whole S Q →
    (∀ X ⊆ S, finrank (ZMod 2) A ≤ finrank (ZMod 2) ↥(whole X A ⊓ whole (S \ X) Q)) →
      ∃ I ⊆ S, Disjoint (lin I) A ∧ Disjoint (lin I) Q ∧ whole I Q = whole S Q

end GroupOptimization.GeneralDeltaIP.Terminal

import GeneralDeltaChallenges.TerminalMax
import GeneralDeltaChallenges.TerminalInduction
import GeneralDeltaChallenges.TerminalFiveTraces

/-! # Restoring a maximal large separation via two smaller drawings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

def TwoSides : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (S X Y : Set K) (Q B : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
    Public Q t → Traces S Q t → Strong S Q → Split S X Y Q B →
    5 ≤ rk (lin X) → DrawThrough (rk (whole S Q) - 1) →
    ∃ (N : Type) (_ : Fintype N) (v : K →ₗ[ZMod 2] Bits N) (w d : K),
      Interface X B v ∧ special B v w ∧ Choice X Q B w d ∧ Drawing X B v ∧
      Traces (Y ∪ five B w d) Q t ∧ rk (whole (Y ∪ five B w d) Q) < rk (whole S Q)

def AssembleSides : Prop :=
  TwoSides → FiveStrong → RestoreSix → Glue → LargeSide

end GroupOptimization.GeneralDeltaIP.Terminal

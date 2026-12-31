import GeneralDeltaChallenges.TerminalFive
import GeneralDeltaChallenges.TerminalBlock

/-! # Sublist traces after adjoining five of the boundary edges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

def FiveTraces : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M N : Type} [Fintype M] [Fintype N] (S X Y : Set K) (Q B : Submodule (ZMod 2) K)
    (t : K →ₗ[ZMod 2] Bits M) (v : K →ₗ[ZMod 2] Bits N) (w d : K),
    Traces S Q t → Split S X Y Q B → Interface X B v →
    special B v w → Choice X Q B w d → Traces (Y ∪ five B w d) Q t

def RestoreSix : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M N : Type} [Fintype M] [Fintype N] (S X Y : Set K) (Q B : Submodule (ZMod 2) K)
    (t : K →ₗ[ZMod 2] Bits M) (v : K →ₗ[ZMod 2] Bits N) (w d : K),
    Public Q t → Traces S Q t → Split S X Y Q B → Interface X B v →
    special B v w → Choice X Q B w d → Strong (Y ∪ five B w d) Q →
    ∀ {V : Type} [Fintype V] (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
      Sketch (Y ∪ five B w d) Q t h → ∀ x ∈ B, Simple (v x) → Simple (h x)

end GroupOptimization.GeneralDeltaIP.Terminal

import GeneralDeltaChallenges.TerminalNeighbors
import GeneralDeltaChallenges.TerminalRemaining

/-! # The complete representation theorem with and without unused vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}

def FullDrawing (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M) [Fintype M] :=
  ∃ (V : Type) (_ : Fintype V) (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
    Sketch S Q t h ∧ (whole S Q).map h = even (M ⊕ V)

def TrimDrawing : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q : Submodule (ZMod 2) K)
    (t : K →ₗ[ZMod 2] Bits M) (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
    Public Q t → Strong S Q → Sketch S Q t h → FullDrawing S Q t

def Represent : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
    Public Q t → Traces S Q t → Strong S Q → FullDrawing S Q t

def ParentOnly : Prop := Clique.Recover → Clique.Covers

end GroupOptimization.GeneralDeltaIP.Terminal

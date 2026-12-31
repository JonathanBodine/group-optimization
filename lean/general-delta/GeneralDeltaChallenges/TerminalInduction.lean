import GeneralDeltaChallenges.TerminalBranch
import GeneralDeltaChallenges.TerminalBlock

/-! # Rank induction and removable columns for a modular clique -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}
    {p : K →ₗ[ZMod 2] K} {e : K}

def Stuck (S : Set K) (Q : Submodule (ZMod 2) K) :=
  ∀ x ∈ S, ¬ Strong (S \ {x}) Q

def LargeSide : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
    Public Q t → Traces S Q t → Strong S Q → Disjoint S (Q : Set K) →
    5 ≤ rk (whole S Q) → DrawThrough (rk (whole S Q) - 1) →
    ¬ Short S Q → Drawing S Q t

def SmallSides : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
    Public Q t → Traces S Q t → Strong S Q → Disjoint S (Q : Set K) →
    5 ≤ rk (whole S Q) → DrawThrough (rk (whole S Q) - 1) →
    Short S Q → Stuck S Q → Drawing S Q t

def Strip : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M), Strong S Q → Strong (outside S Q) Q ∧
    whole (outside S Q) Q = whole S Q ∧
    (Public Q t → Traces S Q t → Drawing (outside S Q) Q t → Drawing S Q t)

def OneLess : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M) (x : K),
    Public Q t → Traces S Q t → Strong S Q → x ∈ S → Strong (S \ {x}) Q →
      Drawing (S \ {x}) Q t → Drawing S Q t

def Induction : Prop := LargeSide → SmallSides → Ambient

end GroupOptimization.GeneralDeltaIP.Terminal

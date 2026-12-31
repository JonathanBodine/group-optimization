import GeneralDeltaChallenges.TerminalLink

/-! # Order three separations with the terminal clique on one side -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}

structure Split [Fintype K] (S X Y : Set K) (Q B : Submodule (ZMod 2) K) : Prop where
  sub : X ⊆ S
  rest : Y = S \ X
  meet : B = boundary X Y Q
  rank : finrank (ZMod 2) B = 3
  left : lin X ≠ whole S Q
  right : whole Y Q ≠ whole S Q

def InheritCut : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    (S X Y : Set K) (Q B : Submodule (ZMod 2) K), Split S X Y Q B → Strong S Q → Strong X B

def FindLink : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    (S X Y : Set K) (Q B : Submodule (ZMod 2) K), Split S X Y Q B → Strong S Q →
      ∃ I ⊆ Y, Disjoint (lin I) B ∧ Disjoint (lin I) Q ∧ whole I Q = whole Y Q

end GroupOptimization.GeneralDeltaIP.Terminal

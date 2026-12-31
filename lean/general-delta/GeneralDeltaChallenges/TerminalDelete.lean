import GeneralDeltaChallenges.TerminalSpokes

/-! # Detecting order-three cuts by deleting a column -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}

def rk (U : Submodule (ZMod 2) K) := finrank (ZMod 2) U

structure Fails (S : Set K) (Q : Submodule (ZMod 2) K) (X Y : Set K) : Prop where
  sub : X ⊆ S
  rest : Y = S \ X
  gap : whole Y Q ≠ whole S Q
  low : rk (boundary X Y Q) ≤ 2

def ProperTriple (S : Set K) (Q : Submodule (ZMod 2) K) (X Y : Set K) : Prop :=
  rk (boundary X Y Q) = 2 ∧ rk (lin X) = 3 ∧ (outside S (whole Y Q)).ncard = 3

def Weak (S : Set K) (Q : Submodule (ZMod 2) K) :=
  ∀ X Y, Fails S Q X Y → ProperTriple S Q X Y

def Short [Fintype K] (S : Set K) (Q : Submodule (ZMod 2) K) :=
  ∀ X Y B, Split S X Y Q B → rk (lin X) = 4

def DeleteRank : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    (S : Set K) (Q : Submodule (ZMod 2) K) (x : K),
    Strong S Q → x ∈ S → whole (S \ {x}) Q = whole S Q

def DeleteSplit : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    (S : Set K) (Q : Submodule (ZMod 2) K) (x : K),
    Strong S Q → 3 ≤ rk Q → 5 ≤ rk (whole S Q) → x ∈ S → ¬ Strong (S \ {x}) Q →
      ∃ X Y B, Split S X Y Q B

end GroupOptimization.GeneralDeltaIP.Terminal

import GeneralDeltaChallenges.TerminalInterface

/-! # The four independent points outside a rank-four separation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}

def outside (S : Set K) (H : Submodule (ZMod 2) K) := S \ (H : Set K)

def Sums (T : Set K) (x : K) := ∃ a ∈ T, ∃ b ∈ T, x = a+b

structure Spokes [Fintype K] (S : Set K) (Q H : Submodule (ZMod 2) K) : Prop where
  public_le : Q ≤ H
  sub : H ≤ whole S Q
  hyper : finrank (ZMod 2) (whole S Q) = finrank (ZMod 2) H + 1
  card : (outside S H).ncard = 4
  rank : finrank (ZMod 2) (lin (outside S H)) = 4
  pairs : ∀ x ∈ S, x ∈ H → x ∈ lin (outside S H) → Sums (outside S H) x

def FourSpokes : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (X : Set K) (B : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
    Interface X B t → finrank (ZMod 2) B = 3 → B ≤ lin X → finrank (ZMod 2) (lin X) = 4 →
      (outside X B).ncard = 4 ∧ lin (outside X B) = lin X ∧
        ∀ z ∈ B, Simple (t z) → Sums (outside X B) z

def CloseCut : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    (S X Y : Set K) (Q B : Submodule (ZMod 2) K), Split S X Y Q B → Strong S Q →
    ∃ X' Y', Split S X' Y' Q B ∧ lin X' = lin X ∧ whole Y' Q = whole Y Q ∧
      ∀ x ∈ S, x ∈ B → x ∈ X'

def SmallCut : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (S X Y : Set K) (Q B : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
    Public Q t → Traces S Q t → Strong S Q → Split S X Y Q B →
    finrank (ZMod 2) (lin X) = 4 → Spokes S Q (whole Y Q)

end GroupOptimization.GeneralDeltaIP.Terminal

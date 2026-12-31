import GeneralDeltaChallenges.TerminalCore

/-! # Representing a finite column set relative to the public subspace -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}

abbrev lin (S : Set K) := Submodule.span (ZMod 2) S

def whole (S : Set K) (Q : Submodule (ZMod 2) K) := Q ⊔ lin S

def boundary (X Y : Set K) (Q : Submodule (ZMod 2) K) := lin X ⊓ whole Y Q

def Strong (S : Set K) (Q : Submodule (ZMod 2) K) :=
  ∀ X ⊆ S, whole (S \ X) Q ≠ whole S Q →
    3 ≤ finrank (ZMod 2) (boundary X (S \ X) Q)

def Traces (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M) :=
  ∀ X ⊆ S, Generated ((lin X ⊓ Q).map t)

def even (M : Type) [Fintype M] : Space M :=
  LinearMap.ker (parity Set.univ)

structure Public [Fintype M] (Q : Submodule (ZMod 2) K)
    (t : K →ₗ[ZMod 2] Bits M) : Prop where
  large : 4 ≤ Fintype.card M
  inj : Set.InjOn t (Q : Set K)
  full : Q.map t = even M

def Drawing (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M) :=
  ∃ (V : Type) (_ : Fintype V) (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
    Set.InjOn h (whole S Q : Set K) ∧ (∀ x ∈ Q, h x = terminal M V (t x)) ∧
      ∀ x ∈ S, Simple (h x)

def Ambient : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
    Public Q t → Traces S Q t → Strong S Q → Drawing S Q t

def Translate : Prop := Ambient → GraphicCore

def NearBase : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
    Public Q t → Traces S Q t → Strong S Q →
    finrank (ZMod 2) (whole S Q) ≤ finrank (ZMod 2) Q + 1 → Drawing S Q t

end GroupOptimization.GeneralDeltaIP.Terminal

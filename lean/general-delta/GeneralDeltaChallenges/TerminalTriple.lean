import GeneralDeltaChallenges.TerminalPivot

/-! # Replacing three points in an affine coset by the triangle of their sums -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}
    {p : K →ₗ[ZMod 2] K} {e : K}

def rim (S : Set K) (H : Submodule (ZMod 2) K) := lin (outside S H) ⊓ H

def replaceThree (S : Set K) (H : Submodule (ZMod 2) K) :=
  (S ∩ (H : Set K)) ∪ (rim S H : Set K)

structure Triple (S : Set K) (Q H : Submodule (ZMod 2) K) : Prop
    extends Hyper S Q H where
  span : whole (S ∩ (H : Set K)) Q = H
  card : (outside S H).ncard = 3
  rank : rk (lin (outside S H)) = 3
  plane : rk (rim S H) = 2
  pairs : ∀ x ∈ rim S H, Sums (outside S H) x

def FindTriple : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    (S : Set K) (Q : Submodule (ZMod 2) K) (X Y : Set K),
    Weak S Q → Fails S Q X Y → Triple S Q (whole Y Q)

def TriangleTraces : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (S : Set K) (Q H : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
    Triple S Q H → Traces S Q t → Traces (replaceThree S H) Q t

def TriangleWeak : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    (S : Set K) (Q : Submodule (ZMod 2) K) (H : Submodule (ZMod 2) K),
    Triple S Q H → Weak S Q → Weak (replaceThree S H) Q

def TriangleDraw : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (S : Set K) (Q H : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
    Triple S Q H → Drawing (replaceThree S H) Q t → Drawing S Q t

end GroupOptimization.GeneralDeltaIP.Terminal

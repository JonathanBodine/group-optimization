import GeneralDeltaChallenges.TerminalDelete

/-! # Projecting away one column along a specified hyperplane -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}
    {p : K →ₗ[ZMod 2] K} {e : K}

structure Hyper (S : Set K) (Q H : Submodule (ZMod 2) K) : Prop where
  public_le : Q ≤ H
  sub : H ≤ whole S Q
  hyper : rk (whole S Q) = rk H + 1

structure Pivot (S : Set K) (Q H : Submodule (ZMod 2) K) (e : K) (p : K →ₗ[ZMod 2] K) : Prop
    extends Hyper S Q H where
  mem : e ∈ outside S H
  fixes : ∀ x ∈ H, p x = x
  shifts : ∀ x ∈ outside S H, p x = x + e
  onto : (whole S Q).map p = H
  ker : whole S Q ⊓ LinearMap.ker p = lin {e}

def drop (S : Set K) (e : K) (p : K →ₗ[ZMod 2] K) := p '' (S \ {e})

def ChoosePivot : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    (S : Set K) (Q H : Submodule (ZMod 2) K) (e : K), Hyper S Q H → e ∈ outside S H →
      ∃ p : K →ₗ[ZMod 2] K, Pivot S Q H e p

def ProjectSpan : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    (S : Set K) (Q H : Submodule (ZMod 2) K) (e : K) (p : K →ₗ[ZMod 2] K),
    Pivot S Q H e p → whole (drop S e p) Q = H

def PivotTraces : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (S : Set K) (Q H : Submodule (ZMod 2) K) (e : K) (p : K →ₗ[ZMod 2] K)
    (t : K →ₗ[ZMod 2] Bits M), Pivot S Q H e p → Traces S Q t → Traces (drop S e p) Q t

end GroupOptimization.GeneralDeltaIP.Terminal

import GeneralDeltaChallenges.TerminalMoves
import GeneralDeltaChallenges.TerminalWitness

/-! # Detecting an extra column by its odd terminal cells -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {h : K →ₗ[ZMod 2] Bits (M ⊕ V)} {U : Set (M ⊕ V)}

structure Sends [Fintype V] (S : Set K) (h : K →ₗ[ZMod 2] Bits V)
    (D T : Set V) (g : V → V) : Prop where
  fixes : ∀ v ∈ T, g v = v
  sends : ∀ v ∈ D, g v ∈ T
  path : ∀ v ∈ D, pair v (g v) ∈ (lin (internal S h g)).map h

def Inner [Fintype M] [Fintype V] (S : Set K) (h : K →ₗ[ZMod 2] Bits (M ⊕ V))
    (x : K) (g : M ⊕ V → M ⊕ V) :=
  Sends S h (support (h x)) (roots M V) g ∧ 3 ≤ wt (collapse g (h x))

def Obstruct : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q : Submodule (ZMod 2) K)
    (t : K →ₗ[ZMod 2] Bits M) (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
    Sketch S Q t h → Public Q t → ∀ x ∈ whole S Q,
    ∀ g : M ⊕ V → M ⊕ V, Inner S h x g → ¬ Traces (insert x (internal S h g)) Q t

def TraceLine : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (S A : Set K) (Q H : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M) (x : K),
    Traces S Q t → A ⊆ S → lin A ≤ H → Q ≤ H → IsLine S H x → Traces (insert x A) Q t

def AvoidFour : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q : Submodule (ZMod 2) K)
    (t : K →ₗ[ZMod 2] Bits M) (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
    Sketch S Q t h → ∀ x ∈ whole S Q, wt (h x) = 4 →
    ∀ g : M ⊕ V → M ⊕ V, Inner S h x g →
    ∀ y ∈ internal S h g, h y ≠ 0 → ¬ support (h y) ⊆ support (h x)

def AddColumn : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q : Submodule (ZMod 2) K)
    (t : K →ₗ[ZMod 2] Bits M) (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
    Sketch S Q t h → Public Q t → Strong S Q → ∀ x ∈ whole S Q,
    Traces (insert x S) Q t → Simple (h x)

end GroupOptimization.GeneralDeltaIP.Terminal

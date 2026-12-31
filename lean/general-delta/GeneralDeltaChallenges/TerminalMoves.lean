import GeneralDeltaChallenges.TerminalNeighbors
import GeneralDeltaChallenges.TerminalAssign

/-! # Rooted maps certified by physical columns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {h : K →ₗ[ZMod 2] Bits (M ⊕ V)} {U : Set (M ⊕ V)}

def internal [Fintype V] (S : Set K) (f : K →ₗ[ZMod 2] Bits V) (g : V → V) :=
  {x ∈ S | collapse g (f x) = 0}

structure Rooted [Fintype M] [Fintype V] (S : Set K) (h : K →ₗ[ZMod 2] Bits (M ⊕ V))
    (g : M ⊕ V → M ⊕ V) : Prop where
  fixes : ∀ v ∈ roots M V, g v = v
  sends : ∀ u ∈ free S h, g u ∈ roots M V
  path : ∀ u ∈ free S h, pair u (g u) ∈ (lin (internal S h g)).map h

def moves (S : Set K) (f : K →ₗ[ZMod 2] Bits V) (J : Set V) (u : V) :=
  insert u (gate S f {u}) \ J

def CanSend [Fintype M] [Fintype V] (S : Set K) (h : K →ₗ[ZMod 2] Bits (M ⊕ V)) (z : Bits (M ⊕ V)) :=
  ∃ g, Rooted S h g ∧ 3 ≤ wt (collapse g z)

def MakeBoard : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q : Submodule (ZMod 2) K)
    (t : K →ₗ[ZMod 2] Bits M) (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
    Sketch S Q t h → (∀ U ⊆ free S h, U.Nonempty → 4 ≤ (gate S h U).ncard) →
    ∀ (z : Bits (M ⊕ V)) (J : Set (M ⊕ V)), J ⊆ support z → J.ncard = 3 →
    support z ⊆ free S h ∪ roots M V →
      Board (free S h) (roots M V) J (moves S h J) z

def ToRoots : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q : Submodule (ZMod 2) K)
    (t : K →ₗ[ZMod 2] Bits M) (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
    Sketch S Q t h → ∀ (z : Bits (M ⊕ V)) (J : Set (M ⊕ V)) (g : M ⊕ V → M ⊕ V),
    Placed (free S h) (roots M V) J (moves S h J) z g → Rooted S h g

def ParityMove : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q : Submodule (ZMod 2) K)
    (t : K →ₗ[ZMod 2] Bits M) (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
    Sketch S Q t h → Strong S Q → ∀ x ∈ whole S Q, 3 ≤ wt (h x) → CanSend S h (h x)

end GroupOptimization.GeneralDeltaIP.Terminal

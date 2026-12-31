import GeneralDeltaChallenges.TerminalBlock
import GeneralDeltaChallenges.TerminalMatching

/-! # Disjoint connections or a set with too few outside neighbors -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {h : K →ₗ[ZMod 2] Bits (M ⊕ V)} {U : Set (M ⊕ V)}

def Blocked (S : Set K) (f : K →ₗ[ZMod 2] Bits V) (D T : Set V) :=
  ∃ U ⊆ covered S f \ T, U.Nonempty ∧
    (gate S f U).ncard < (D ∩ (U ∪ gate S f U)).ncard

def PathsOrBlock : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {V : Type} [Fintype V] (S : Set K) (f : K →ₗ[ZMod 2] Bits V) (D T : Set V),
    (∀ x ∈ S, Simple (f x)) → D ⊆ covered S f ∪ T →
    Blocked S f D T ∨ ∃ g, Sends S f D T g ∧ Set.InjOn g D

def FourPaths : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q : Submodule (ZMod 2) K)
    (t : K →ₗ[ZMod 2] Bits M) (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
    Sketch S Q t h → ∀ x ∈ whole S Q, wt (h x) = 4 →
    Blocked S h (support (h x)) (roots M V) ∨ ∃ g, Inner S h x g

end GroupOptimization.GeneralDeltaIP.Terminal

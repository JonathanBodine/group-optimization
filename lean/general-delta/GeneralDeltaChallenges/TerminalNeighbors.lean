import GeneralDeltaChallenges.TerminalDelete

/-! # The neighbor bound in a drawing -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {h : K →ₗ[ZMod 2] Bits (M ⊕ V)} {U : Set (M ⊕ V)}

structure Sketch (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M)
    (h : K →ₗ[ZMod 2] Bits (M ⊕ V)) : Prop where
  inj : Set.InjOn h (whole S Q : Set K)
  acts : ∀ x ∈ Q, h x = terminal M V (t x)
  edges : ∀ x ∈ S, Simple (h x)

def roots (M V : Type) : Set (M ⊕ V) := Set.range Sum.inl

def covered (S : Set K) (f : K →ₗ[ZMod 2] Bits V) := {v | ∃ x ∈ S, v ∈ support (f x)}

def free (S : Set K) (h : K →ₗ[ZMod 2] Bits (M ⊕ V)) := covered S h \ roots M V

def incident (S : Set K) (f : K →ₗ[ZMod 2] Bits V) (U : Set V) :=
  {x ∈ S | ∃ u ∈ U, u ∈ support (f x)}

def gate (S : Set K) (f : K →ₗ[ZMod 2] Bits V) (U : Set V) :=
  covered (incident S f U) f \ U

def BoundarySupport : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q : Submodule (ZMod 2) K)
    (t : K →ₗ[ZMod 2] Bits M) (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
    Sketch S Q t h → ∀ X ⊆ S, ∀ Z : Set (M ⊕ V), covered X h ∩
      (covered (S \ X) h ∪ roots M V) ⊆ Z →
      rk (boundary X (S \ X) Q) ≤ Z.ncard - 1

def Neighbors : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q : Submodule (ZMod 2) K)
    (t : K →ₗ[ZMod 2] Bits M) (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
    Sketch S Q t h → Strong S Q → ∀ U ⊆ free S h, U.Nonempty → 4 ≤ (gate S h U).ncard

end GroupOptimization.GeneralDeltaIP.Terminal

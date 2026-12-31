import GeneralDeltaChallenges.TerminalTriple

/-! # Splitting the common end of a star and restoring a triple -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}
    {p : K →ₗ[ZMod 2] K} {e : K}

def Centered (S : Set K) (H : Submodule (ZMod 2) K) (e : K) (h : K →ₗ[ZMod 2] Bits V) :=
  ∃ c : V, ∀ x ∈ outside S H, ∃ a, h (x+e) = pair a c

def Branch : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M V : Type} [Fintype M] [Fintype V]
    (S : Set K) (Q H : Submodule (ZMod 2) K) (e : K) (t : K →ₗ[ZMod 2] Bits M)
    (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
    Hyper S Q H → e ∈ outside S H → Set.InjOn h (H : Set K) →
    (∀ x ∈ Q, h x = terminal M V (t x)) → (∀ x ∈ S, x ∈ H → Simple (h x)) →
    Centered S H e h → Drawing S Q t

def DrawThrough (n : ℕ) :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M), rk (whole S Q) ≤ n →
    Public Q t → Traces S Q t → Strong S Q → Drawing S Q t

def WeakDraw : Prop :=
  ∀ n, DrawThrough n →
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M), rk (whole S Q) ≤ n →
    Public Q t → Traces S Q t → Weak S Q → Drawing S Q t

end GroupOptimization.GeneralDeltaIP.Terminal

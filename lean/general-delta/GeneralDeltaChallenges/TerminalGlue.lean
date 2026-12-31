import GeneralDeltaChallenges.TerminalNeighbors
import GeneralDeltaChallenges.TerminalInterface

/-! # Gluing compatible drawings at a public clique -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

def Align : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {N W : Type} [Fintype N] [Fintype W] (B : Submodule (ZMod 2) K)
    (v : K →ₗ[ZMod 2] Bits N) (h : K →ₗ[ZMod 2] Bits W),
    Public B v → Set.InjOn h (B : Set K) → (∀ x ∈ B, Simple (v x) → Simple (h x)) →
      ∃ f : N → W, Injective f ∧ ∀ x ∈ B, collapse f (v x) = h x

def Amalgamate : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] {W : Type}
    (P R : Submodule (ZMod 2) K) (f g : K →ₗ[ZMod 2] Bits W),
    Set.InjOn f (P : Set K) → Set.InjOn g (R : Set K) →
    (∀ x ∈ P, x ∈ R → f x = g x) → (∀ x ∈ P, ∀ y ∈ R, f x = g y → x ∈ R) →
      ∃ h : K →ₗ[ZMod 2] Bits W, Set.InjOn h ((P ⊔ R : Submodule (ZMod 2) K) : Set K) ∧
        (∀ x ∈ P, h x = f x) ∧ (∀ x ∈ R, h x = g x)

def Glue : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M N : Type} [Fintype M] [Fintype N] (S X Y : Set K) (Q B : Submodule (ZMod 2) K)
    (t : K →ₗ[ZMod 2] Bits M) (v : K →ₗ[ZMod 2] Bits N),
    Split S X Y Q B → Public B v → Drawing X B v →
    ∀ {V : Type} [Fintype V] (h : K →ₗ[ZMod 2] Bits (M ⊕ V)), Sketch Y Q t h →
      (∀ x ∈ B, Simple (v x) → Simple (h x)) → Drawing S Q t

end GroupOptimization.GeneralDeltaIP.Terminal

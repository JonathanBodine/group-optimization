import GeneralDeltaChallenges.TerminalPaths
import GeneralDeltaChallenges.TerminalFive

/-! # Tracing two matchings in the drawing on the large side -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

def FreeRank : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {N W : Type} [Fintype N] [Fintype W] (X : Set K) (B : Submodule (ZMod 2) K)
    (v : K →ₗ[ZMod 2] Bits N) (h : K →ₗ[ZMod 2] Bits (N ⊕ W)),
    Interface X B v → Sketch X B v h → 5 ≤ rk (lin X) →
      2 ≤ (free X h).ncard

def Unblocked : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {N W : Type} [Fintype N] [Fintype W] (X : Set K) (B : Submodule (ZMod 2) K)
    (v : K →ₗ[ZMod 2] Bits N) (h : K →ₗ[ZMod 2] Bits (N ⊕ W)),
    Interface X B v → Sketch X B v h → 5 ≤ rk (lin X) →
    ∀ D ⊆ roots N W, D.ncard = 2 → ¬ Blocked X h D (roots N W \ D)

def TraceMatching : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {N W : Type} [Fintype N] [Fintype W] (X : Set K) (B : Submodule (ZMod 2) K)
    (v : K →ₗ[ZMod 2] Bits N) (h : K →ₗ[ZMod 2] Bits (N ⊕ W)),
    Interface X B v → Sketch X B v h → rk B = 3 → B ≤ lin X →
    ∀ w, special B v w → ∀ x ∈ B, x ≠ 0 → x ≠ w →
    let D := support (h x)
    ∀ g, Sends X h D (roots N W \ D) g → Set.InjOn g D →
      ∃ P, Plane X B w P ∧ x ∉ P

def TwoMatchings : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {N W : Type} [Fintype N] [Fintype W] (X : Set K) (B : Submodule (ZMod 2) K)
    (v : K →ₗ[ZMod 2] Bits N) (h : K →ₗ[ZMod 2] Bits (N ⊕ W)),
    Interface X B v → Sketch X B v h → rk B = 3 → B ≤ lin X →
    5 ≤ rk (lin X) → ∀ w, special B v w → Repeated X B w

end GroupOptimization.GeneralDeltaIP.Terminal

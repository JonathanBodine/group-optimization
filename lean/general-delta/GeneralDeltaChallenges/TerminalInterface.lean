import GeneralDeltaChallenges.TerminalRestrict
import GeneralDeltaChallenges.TerminalProject

/-! # Every order-three boundary away from the public clique carries its own four-terminal clique -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}

structure Interface [Fintype M] (X : Set K) (B : Submodule (ZMod 2) K)
    (t : K →ₗ[ZMod 2] Bits M) : Prop where
  card : Fintype.card M = 4
  pub : Public B t
  traces : Traces X B t
  strong : Strong X B
  lines : ∀ x ∈ B, Simple (t x) → IsLine X B x

def MakeInterface : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (X : Set K) (B : Submodule (ZMod 2) K) (u : K →ₗ[ZMod 2] Bits M),
    finrank (ZMod 2) B = 3 → Strong X B → ¬ lin X ≤ B →
    Set.InjOn u (B : Set K) → B.map u ≤ even M → Traces X B u →
      ∃ (N : Type) (_ : Fintype N) (v : K →ₗ[ZMod 2] Bits N), Interface X B v

def CutInterface : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (S X Y : Set K) (Q B : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
    Public Q t → Traces S Q t → Strong S Q → Split S X Y Q B →
      ∃ (N : Type) (_ : Fintype N) (v : K →ₗ[ZMod 2] Bits N), Interface X B v

end GroupOptimization.GeneralDeltaIP.Terminal

import GeneralDeltaChallenges.TerminalFive

/-! # A maximal large cut and the effect of the five added edges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {h : K →ₗ[ZMod 2] Bits (M ⊕ V)} {U : Set (M ⊕ V)}
    {N W : Type} {v : K →ₗ[ZMod 2] Bits N} {w d : K}

structure MaxCut [Fintype K] (S X Y : Set K) (Q B : Submodule (ZMod 2) K) : Prop
    extends Split S X Y Q B where
  large : 5 ≤ rk (lin X)
  maximal : ∀ X' Y' B', Split S X' Y' Q B' → X ⊆ X' → X' ⊆ X

def FindMax : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    (S : Set K) (Q : Submodule (ZMod 2) K), ¬ Short S Q → ∃ X Y B, MaxCut S X Y Q B

def FiveStrong : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    (S X Y : Set K) (Q B : Submodule (ZMod 2) K) (w d : K),
    3 ≤ rk Q → Strong S Q → MaxCut S X Y Q B → w ∈ B → w ≠ 0 →
    Choice X Q B w d → Strong (Y ∪ five B w d) Q

end GroupOptimization.GeneralDeltaIP.Terminal

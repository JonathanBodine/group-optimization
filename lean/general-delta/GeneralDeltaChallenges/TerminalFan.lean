import GeneralDeltaChallenges.TerminalInduction
import GeneralDeltaChallenges.TerminalLift

/-! # Choosing and drawing the projection of four spokes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}
    {p : K →ₗ[ZMod 2] K} {e : K}
    {a b c : K} {h : K →ₗ[ZMod 2] Bits (M ⊕ V)}

structure Fan [Fintype K] (S : Set K) (Q H : Submodule (ZMod 2) K) (e : K)
    (p : K →ₗ[ZMod 2] K) : Prop where
  spokes : Spokes S Q H
  pivot : Pivot S Q H e p
  keep : TwoSum S H → ∃ a ∈ outside S H \ {e}, ∃ b ∈ outside S H \ {e}, a ≠ b ∧ a+b ∈ S

structure Crossing (S : Set K) (H : Submodule (ZMod 2) K) (e : K)
    (h : K →ₗ[ZMod 2] Bits V) (a b c : K) : Prop where
  triple : outside S H \ {e} = {a,b,c}
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  four : wt (h (a+b)) = 4

def ChooseFan : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    (S : Set K) (Q H : Submodule (ZMod 2) K),
    Spokes S Q H → ∃ e p, Fan S Q H e p

def FanOrCross : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q H : Submodule (ZMod 2) K)
    (e : K) (p : K →ₗ[ZMod 2] K) (t : K →ₗ[ZMod 2] Bits M)
    (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
    Fan S Q H e p → Sketch (drop S e p) Q t h →
      Centered S H e h ∨ ∃ a b c, Crossing S H e h a b c

def CrossDraw : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q H : Submodule (ZMod 2) K)
    (e : K) (p : K →ₗ[ZMod 2] K) (t : K →ₗ[ZMod 2] Bits M)
    (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
    Public Q t → Traces S Q t → Strong S Q → Disjoint S (Q : Set K) →
    5 ≤ rk (whole S Q) → DrawThrough (rk (whole S Q) - 1) →
    Short S Q → Fan S Q H e p → Sketch (drop S e p) Q t h →
    ∀ a b c, Crossing S H e h a b c → Drawing S Q t

def CrossStep : Prop := CrossDraw → SmallSides

end GroupOptimization.GeneralDeltaIP.Terminal

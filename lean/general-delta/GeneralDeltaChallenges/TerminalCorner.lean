import GeneralDeltaChallenges.TerminalFan
import GeneralDeltaChallenges.TerminalPaths
import GeneralDeltaChallenges.TerminalTip

/-! # The blocked four-point word and the last projected spoke -/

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

def window (S : Set K) (H : Submodule (ZMod 2) K) (p : K →ₗ[ZMod 2] K) (a b : K) :=
  (S ∩ (H : Set K)) ∪ {p a,p b}

structure Corner (S : Set K) (H : Submodule (ZMod 2) K) (p : K →ₗ[ZMod 2] K)
    (h : K →ₗ[ZMod 2] Bits V) (a b c : K) (U Z : Set V) : Prop where
  used : U ⊆ covered (window S H p a b) h
  some : U.Nonempty
  small : Z.ncard ≤ 3
  gate_le : gate (window S H p a b) h U ⊆ Z
  ends : support (h (a+b)) ⊆ U ∪ Z
  extra : (support (h (p c)) \ (U ∪ Z)).ncard ≤ 1

def BlockCross : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q H : Submodule (ZMod 2) K)
    (e : K) (p : K →ₗ[ZMod 2] K) (t : K →ₗ[ZMod 2] Bits M)
    (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
    Public Q t → Traces S Q t → Fan S Q H e p → Sketch (drop S e p) Q t h →
    ∀ a b c, Crossing S H e h a b c →
      Blocked (window S H p a b) h (support (h (a+b))) (roots M V)

def LastEnd : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q H : Submodule (ZMod 2) K)
    (e : K) (p : K →ₗ[ZMod 2] K) (t : K →ₗ[ZMod 2] Bits M)
    (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
    Fan S Q H e p → Sketch (drop S e p) Q t h →
    (¬ TwoSum S H → Strong (drop S e p) Q) →
    ∀ a b c, Crossing S H e h a b c →
    Blocked (window S H p a b) h (support (h (a+b))) (roots M V) →
      ∃ U Z, Corner S H p h a b c U Z ∧ Disjoint U (roots M V)

def CornerTip : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q H : Submodule (ZMod 2) K)
    (e : K) (p : K →ₗ[ZMod 2] K) (t : K →ₗ[ZMod 2] Bits M)
    (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
    Public Q t → Strong S Q → Disjoint S (Q : Set K) → Short S Q →
    Fan S Q H e p → Sketch (drop S e p) Q t h →
    ∀ a b c, Crossing S H e h a b c →
    ∀ U Z, Corner S H p h a b c U Z → Disjoint U (roots M V) →
      ∃ m χ, Tip S Q t c m χ

end GroupOptimization.GeneralDeltaIP.Terminal

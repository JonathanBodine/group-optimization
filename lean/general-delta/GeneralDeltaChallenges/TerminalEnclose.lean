import GeneralDeltaChallenges.TerminalCorner

/-! # Grouping the four spokes with every column incident to the blocked set -/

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

structure Encloses (S : Set K) (H : Submodule (ZMod 2) K) (p : K →ₗ[ZMod 2] K)
    (h : K →ₗ[ZMod 2] Bits V) (X : Set K) (U Z : Set V) (c : K) : Prop where
  sub : X ⊆ S
  outer : outside S H ⊆ X
  last : c ∈ X
  size : Z.ncard ≤ 3
  ends : ∀ x ∈ X, x ≠ c → support (h (p x)) ⊆ U ∪ Z
  extra : (support (h (p c)) \ (U ∪ Z)).ncard ≤ 1
  meets : ∃ x ∈ X, ∃ v ∈ U, v ∈ support (h (p x))
  misses : ∀ x ∈ S \ X, Disjoint (support (h x)) U

def Enclose : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q H : Submodule (ZMod 2) K)
    (e : K) (p : K →ₗ[ZMod 2] K) (t : K →ₗ[ZMod 2] Bits M)
    (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
    Fan S Q H e p → Sketch (drop S e p) Q t h →
    ∀ a b c, Crossing S H e h a b c →
    ∀ U Z, Corner S H p h a b c U Z →
      ∃ X, Encloses S H p h X U Z c

def Squeeze : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q H : Submodule (ZMod 2) K)
    (e : K) (p : K →ₗ[ZMod 2] K) (t : K →ₗ[ZMod 2] Bits M)
    (h : K →ₗ[ZMod 2] Bits (M ⊕ V))
    (X : Set K) (U Z : Set (M ⊕ V)) (c : K),
    Strong S Q → Short S Q → Fan S Q H e p → Sketch (drop S e p) Q t h →
    Encloses S H p h X U Z c → Disjoint U (roots M V) →
      lin X = whole S Q ∧ rk (whole (S \ X) Q) = 3

end GroupOptimization.GeneralDeltaIP.Terminal

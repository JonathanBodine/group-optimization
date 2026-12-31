import GeneralDeltaChallenges.TerminalPivot

/-! # Lifting a failed cut through a one-column projection -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}
    {p : K →ₗ[ZMod 2] K} {e : K}

def TwoSum (S : Set K) (H : Submodule (ZMod 2) K) :=
  ∃ x ∈ S, x ≠ 0 ∧ Sums (outside S H) x

def LiftFailure : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    (S : Set K) (Q H : Submodule (ZMod 2) K) (e : K) (p : K →ₗ[ZMod 2] K) (U V : Set K),
    Pivot S Q H e p → 3 ≤ rk Q → Strong S Q → Fails (drop S e p) Q U V →
    ∃ X Y B, Split S X Y Q B ∧ e ∈ B ∧ rk (boundary U V Q) = 2 ∧
      rk (lin X) = rk (lin U) + 1 ∧ p '' outside S (whole Y Q) = outside (drop S e p) (whole V Q)

def CollapseSpokes : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    (S : Set K) (Q H : Submodule (ZMod 2) K) (e : K) (p : K →ₗ[ZMod 2] K) (R : Submodule (ZMod 2) K),
    Pivot S Q H e p → Spokes S Q R → e ∈ R → e ∈ lin (outside S R) →
      (p '' outside S R).ncard = 3 ∧ TwoSum S H

def PivotWeak : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (S : Set K) (Q H : Submodule (ZMod 2) K) (e : K) (p : K →ₗ[ZMod 2] K)
    (t : K →ₗ[ZMod 2] Bits M), Public Q t → Traces S Q t → Strong S Q → Short S Q →
    Pivot S Q H e p → Weak (drop S e p) Q ∧ (¬ TwoSum S H → Strong (drop S e p) Q)

end GroupOptimization.GeneralDeltaIP.Terminal

import GeneralDeltaChallenges.TerminalGlue

/-! # Matching planes and a choice of five boundary edges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {h : K →ₗ[ZMod 2] Bits (M ⊕ V)} {U : Set (M ⊕ V)}
    {N W : Type} {v : K →ₗ[ZMod 2] Bits N} {w d : K}

def special (B : Submodule (ZMod 2) K) (v : K →ₗ[ZMod 2] Bits N) (w : K) :=
  w ∈ B ∧ w ≠ 0 ∧ v w = (fun _ ↦ 1) ∧ ∀ x ∈ B, Simple (v x) ↔ x ≠ w

def five (B : Submodule (ZMod 2) K) (w d : K) :=
  {x ∈ B | x ≠ 0 ∧ x ≠ w ∧ x ≠ d}

def Plane (X : Set K) (B : Submodule (ZMod 2) K) (w : K) (P : Submodule (ZMod 2) K) :=
  P ≤ B ∧ rk P = 2 ∧ w ∈ P ∧ ∃ A ⊆ X, lin A ⊓ B = P

def Repeated (X : Set K) (B : Submodule (ZMod 2) K) (w : K) :=
  ∀ x ∈ B, x ≠ 0 → x ≠ w → ∃ P, Plane X B w P ∧ x ∉ P

def Choice (X : Set K) (Q B : Submodule (ZMod 2) K) (w d : K) :=
  d ∈ B ∧ d ≠ 0 ∧ d ≠ w ∧
  (∀ P, P ≤ B → rk P = 2 → w ∈ P → d ∉ P → Plane X B w P) ∧
  (∀ P, P ≤ B → rk P = 2 → w ∉ P → d ∉ P → P ≤ Q → B ≤ Q)

def FourWord : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {N : Type} [Fintype N] (X : Set K) (B : Submodule (ZMod 2) K)
    (v : K →ₗ[ZMod 2] Bits N), Interface X B v → ∃ w, special B v w

def ChooseFive : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    (X : Set K) (Q B : Submodule (ZMod 2) K) (w : K),
    rk B = 3 → w ∈ B → w ≠ 0 → Repeated X B w → ∃ d, Choice X Q B w d

def SplitFive : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    (B : Submodule (ZMod 2) K) (w d : K), rk B = 3 → w ∈ B → w ≠ 0 →
    d ∈ B → d ≠ 0 → d ≠ w →
    ∀ P R : Submodule (ZMod 2) K, P ≤ B → R ≤ B → P ≠ B → R ≠ B →
    five B w d ⊆ (P : Set K) ∪ (R : Set K) →
      rk P = 2 ∧ rk R = 2 ∧ w ∉ P ∧ w ∉ R ∧ d ∉ P ∧ d ∉ R

def FourOfFive : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    (B : Submodule (ZMod 2) K) (w d : K), rk B = 3 → w ∈ B → w ≠ 0 →
    d ∈ B → d ≠ 0 → d ≠ w →
      lin {x ∈ five B w d | x + d ∈ five B w d} = B

end GroupOptimization.GeneralDeltaIP.Terminal

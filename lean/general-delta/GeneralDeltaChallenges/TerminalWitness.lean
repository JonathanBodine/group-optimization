import GeneralDeltaChallenges.TerminalEncode

/-! # A component seeing an entire interface and every simultaneous reading -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}

def IsLine (X : Set K) (B : Submodule (ZMod 2) K) (x : K) :=
  ∃ D ⊆ X, lin D ⊓ B = lin {x}

def FullComponent : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {E : Type} [Fintype E] (m : Bits E →ₗ[ZMod 2] K) (B : Submodule (ZMod 2) K),
    finrank (ZMod 2) B = 3 → Strong (columns m) B → ¬ lin (columns m) ≤ B →
      ∃ C : Set E, Component (B.comap m) C ∧ (center (B.comap m) Cᶜ).map m = B

def Witness : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    (X : Set K) (B : Submodule (ZMod 2) K),
    finrank (ZMod 2) B = 3 → Strong X B → ¬ lin X ≤ B →
    ∀ f g : K →ₗ[ZMod 2] ZMod 2, (∃ x ∈ B, f x ≠ 0) → (∃ y ∈ B, g y ≠ 0) →
      ∃ z ∈ B, IsLine X B z ∧ f z ≠ 0 ∧ g z ≠ 0

end GroupOptimization.GeneralDeltaIP.Terminal

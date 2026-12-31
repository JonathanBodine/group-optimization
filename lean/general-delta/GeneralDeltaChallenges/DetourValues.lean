import GeneralDeltaChallenges.DetourWall

/-! # A finite set of values for an observation in a two-dimensional section -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Detour

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision BoxGrid Switch

variable {E V I J R : Type} {a z : E → V} {e : E} {C : I → V → ℚ}
    {p b d h k m n : ℕ} {S : Set V}

def small (t : ℚ) := t = 0 ∨ t = 1 ∨ t = -1

def Values : Prop :=
  ∀ d : ℕ, ∃ A : Set ℚ, A.Finite ∧
    ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)) (P : Set E),
    rho L ≤ d → finrank ℚ L ≤ 2 →
    (∀ y ∈ L, (∀ i ∈ P, y i = 0) → y = 0) →
    ∀ x ∈ L, (∀ i ∈ P, small (x i)) → ∀ j, x j ∈ A

def pinned (L : Submodule ℚ (E → ℚ)) (S : Set E) :=
  L ⊓ LinearMap.ker (restrictCoords ℚ S)

def PinValues : Prop :=
  ∀ d : ℕ, ∃ A : Set ℚ, A.Finite ∧
    ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)) (P S : Set E),
    rho L ≤ d → finrank ℚ (pinned L S) ≤ 2 →
    (∀ y ∈ L, (∀ i ∈ P, y i = 0) → y = 0) →
    ∀ x ∈ pinned L S, (∀ i ∈ P, small (x i)) → ∀ j, x j ∈ A

end GroupOptimization.GeneralDeltaIP.Detour

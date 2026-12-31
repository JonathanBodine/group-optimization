import GeneralDeltaChallenges.CapPruneLine

/-! # A rank-one witness for strict cap descent -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.CapPrune

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Prune Block Detour

variable {E V I J M : Type} {n m d k : ℕ} {L : Submodule ℚ (E → ℚ)}
    {S P W D R : Set E} {U X : Space E} {Y : Space I}

def Witness [Fintype E] (L : Submodule ℚ (E → ℚ)) (W D : Set E) :=
  D ⊆ W ∧ finrank ℚ (project (pinned L D) W) = 1 ∧
    1 < rho (project (pinned L D) W)

def Pivot : Prop :=
  ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)) (W : Set E),
    1 < rho (project L W) → rho L ≤ rho (project L W) →
      ∃ (D : Set E) (x : Bits E), Witness L W D ∧ x ∈ center (modTwo L) D ∧
        restrictCoords (ZMod 2) W x ≠ 0

def Progress : Prop :=
  ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)) (W D R : Set E),
    Witness L W D → D ⊆ R →
    (∃ x ∈ center (modTwo L) R, restrictCoords (ZMod 2) W x ≠ 0) →
      rho (project L R) < rho L

def Cost : Prop :=
  ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)) (W D : Set E),
    Witness L W D →
      distance (center (modTwo L) W) (center (modTwo L) D) ≤ 1 + Nat.log 2 (rho L)

end GroupOptimization.GeneralDeltaIP.CapPrune

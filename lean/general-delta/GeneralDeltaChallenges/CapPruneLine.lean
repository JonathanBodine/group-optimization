import GeneralDeltaChallenges.DetourValues
import GeneralDeltaChallenges.PruneGrid

/-! # Finding a rational line of cap greater than one -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.CapPrune

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Prune Block Detour

variable {E V I J M : Type} {n m d k : ℕ} {L : Submodule ℚ (E → ℚ)}
    {S P W D R : Set E} {U X : Space E} {Y : Space I}

def Deviates (x : E → ℚ) := ∃ i j, x i ≠ 0 ∧ x j ≠ 0 ∧ x i ≠ x j ∧ x i ≠ -x j

def BadVector : Prop :=
  ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)), 1 < rho L →
    ∃ D : Set E, finrank ℚ (pinned L D) = 1 ∧ ∃ x ∈ pinned L D, Deviates x

def BadLine : Prop :=
  ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)), 1 < rho L →
    ∃ D : Set E, finrank ℚ (pinned L D) = 1 ∧ 1 < rho (pinned L D)

def Strict : Prop :=
  ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)) (S : Set E),
    rho L ≤ rho (project L S) →
      modTwo (project L S) = project (modTwo L) S ∧
      modTwo (pinned L S) = center (modTwo L) S ∧ rho (pinned L S) ≤ 1

def ProjectDeviation : Prop :=
  ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)) (S : Set E),
    finrank ℚ (project L S) = 1 → (∃ x ∈ project L S, Deviates x) → 1 < rho L

end GroupOptimization.GeneralDeltaIP.CapPrune

import GeneralDeltaChallenges.ExchangeMinor

/-! # Bounding the number of surviving step coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision Detour

variable {F E V X I J W : Type} {a z : E → V} {f : E} {C : I → V → ℚ}
    {n k d m b p h : ℕ} {K : Type} [Field K]

variable {D : E → ℕ} {s : J → Fin (D f + 1)} {H : Set F}
    {L : Submodule ℚ (F ⊕ Steps D → ℚ)}

def AtPath (D : E → ℕ) (f : E) (R : Submodule ℚ (F ⊕ Nodes V D → ℚ)) :=
  ∀ w ∈ R, (∀ j, w (.inr (internal V D f j)) = 0) → w = 0

def StepRank : Prop :=
  ∀ {F E V : Type} [Fintype F] [Fintype E] [Fintype V]
    (a z : E → V) (D : E → ℕ) (f : E) (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (H : Set F),
    finrank ℚ ((off F (Steps D) ℚ (dual L) H).map (along F ℚ D f)) ≤
      finrank ℚ (readings (source a D) (target z D) (dual L) H) + 1

def Factors : Prop :=
  ∀ {F E V : Type} [Fintype F] [Fintype E] [Fintype V]
    (a z : E → V) (D : E → ℕ) (f : E) (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (H : Set F),
    AtPath D f (readings (source a D) (target z D) (dual L) H) →
      ∀ w ∈ off F (Steps D) ℚ (dual L) H,
        along F ℚ D f w = 0 → rhs F ℚ a z D f w = 0

end GroupOptimization.GeneralDeltaIP.PathExchange

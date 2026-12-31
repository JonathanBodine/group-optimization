import GeneralDeltaChallenges.ExchangeFlux

/-! # Saturated pin transfer and a restriction that retains an injective list -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision Detour

variable {F E V X I J W : Type} {a z : E → V} {f : E} {C : I → V → ℚ}
    {n k d m b p h : ℕ} {K : Type} [Field K]

open PotentialTable TableCut Mark Switch

variable {T : Relations.Rel F V} {A B : Set V} {Y : Set W} {own : V → W}

variable {L : Submodule ℚ (F ⊕ E → ℚ)} {U : Relations.Rel F E} {H : Set F}

def OffCap : Prop :=
  ∀ {F E : Type} [Fintype F] [Fintype E] (L : Submodule ℚ (F ⊕ E → ℚ)) (H : Set F),
    rho (off F E ℚ L H) ≤ rho L ∧ modTwo (off F E ℚ L H) ≤ off F E (ZMod 2) (modTwo L) H ∧
      distance (modTwo (off F E ℚ L H)) (off F E (ZMod 2) (modTwo L) H) ≤ Nat.log 2 (rho L)

def ExtraPins : Prop :=
  ∀ {F V : Type} [Fintype F] [Fintype V] (R : Submodule ℚ (F ⊕ V → ℚ)) (B : Set V),
    Set.InjOn (side F V ℚ) ↑R →
    ∃ J : Set F, J.ncard ≤ finrank ℚ R - finrank ℚ (project R (Sum.inr '' B)) ∧
      ∀ w ∈ off F V ℚ R J, (∀ v ∈ B, w (.inr v) = 0) → w = 0

def Nested : Prop :=
  ∀ {F E : Type} [Fintype F] [Fintype E] (L : Submodule ℚ (F ⊕ E → ℚ)) (H J : Set F),
    modTwo (off F E ℚ L (H ∪ J)) ≤ modTwo (off F E ℚ L H) ∧
      distance (modTwo (off F E ℚ L (H ∪ J))) (modTwo (off F E ℚ L H)) ≤ J.ncard

end GroupOptimization.GeneralDeltaIP.PathExchange

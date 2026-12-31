import GeneralDeltaChallenges.WallRegionSites

/-! # Separating the two shores of a gap in an occupied region -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

def Splits (U : Space E) (S T : Set E) : Prop :=
  ∀ x ∈ U, (∀ e ∉ S ∪ T, x e = 0) → S.indicator x ∈ U

def Apart (U : Space E) (S T : Set E) : Prop :=
  ∀ x ∈ U, ∃ y ∈ U, (∀ e ∈ S, y e = x e) ∧ ∀ e ∈ T, y e = 0

def DualSplit : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (S T : Set E), Disjoint S T →
    (Apart U S T ↔ Splits (dual U) S T)

def Uncut : Prop :=
  ∀ {E J : Type} [Fintype E] (U : Space E) (z : E → J), QuotientDevice.Clean U z →
    ∀ (c : J) (S T : Set E), S ∪ T = fiber z c → Splits U S T → S.Nonempty → S = fiber z c

def Primal : Prop :=
  ∀ a m t (P : Panel a m t) (S T : Set P.Labels), Disjoint (P.sites S) (P.sites T) →
    Apart P.R S T

end GroupOptimization.GeneralDeltaIP.WallRegion

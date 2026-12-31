import GeneralDeltaChallenges.WallRegionPanel

/-! # Rank of tests on a shore after pinning a few potential coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

def ReadRank : Prop :=
  ∀ {F E I J : Type} [Fintype F] [Fintype E] [Fintype I] [Fintype J]
    (U : Space F) (f : Bits F →ₗ[ZMod 2] Bits E) (S : Set E)
    (p : Bits F →ₗ[ZMod 2] Bits I) (g : Bits E →ₗ[ZMod 2] Bits J),
    (∀ x, g (S.indicator x) = g x) → (U.map f).map g = ⊤ →
    (∀ x ∈ U, (∀ i ∉ S, f x i = 0) → p x = 0 → g (f x) = 0) →
    Nat.card J ≤ cutOrder (U.map f) S + Nat.card I

def Signals : Prop :=
  ∀ {E J : Type} [Fintype J] (U : Space E) (g : Bits E →ₗ[ZMod 2] Bits J),
    (∀ j, ∃ x ∈ U, g x j = 1 ∧ ∀ i, i ≠ j → g x i = 0) → U.map g = ⊤

end GroupOptimization.GeneralDeltaIP.WallRegion

import GeneralDeltaChallenges.WallRegionDisk
import GeneralDeltaChallenges.WallRegionDiameter

/-! # A protected central disk in panel coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

def Panel.central (P : Panel a m t) (c : Site P.r) :=
  col c = P.x + 12*t ∧ row c = P.y + 6*t

def Hub : Prop :=
  ∀ a m t (P : Panel a m t), ∃ c, P.central c

def Clearance : Prop :=
  ∀ a m t (P : Panel a m t) (c : Site P.r), P.central c →
    (∀ v, far t c v → P.deep v t) ∧
    (∀ v ∈ P.sites P.B, ¬ far t c v)

def Occupied : Prop :=
  ∀ a m t (P : Panel a m t), ∀ v ∈ P.interior, ∃ e, v ∈ P.loc e

def Panel.blocks (P : Panel a m t) (z : P.Labels → P.Labels) (X : Set (Site P.r)) :=
  z '' P.touches X

def Central : Prop :=
  ∀ a m t (P : Panel a m t) {M : Type} [Fintype M] (L : Space P.Labels)
    (z : P.Labels → P.Labels) (s : M → P.Labels) (f : Bits P.Labels →ₗ[ZMod 2] Bits M),
    Brick.Model P.R L P.lengths P.steps z s f →
    ∀ c, P.central c → ∀ d, d + reach a m ≤ t →
      ∀ X ⊆ ball c d, P.blocks z X ⊆ Brick.free z P.B ∧
        P.sites (z ⁻¹' P.blocks z X) ⊆ ball c (d + reach a m)

end GroupOptimization.GeneralDeltaIP.WallRegion

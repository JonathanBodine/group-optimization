import GeneralDeltaChallenges.WallRegionHub

/-! # Joining the overlaps of disks throughout a square band -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

def LongBelt : Prop :=
  ∀ r u (c : Site r), 10 ≤ u → depth c (128*u) →
    ∀ w : Bits (Site r),
    (∀ i, lo r i ∈ ring c (2*u) (96*u) → hi r i ∈ ring c (2*u) (96*u) →
      w (lo r i) = w (hi r i)) →
    ∃ b, ∀ v ∈ ring c (2*u) (96*u), w v = b

def Overlap : Prop :=
  ∀ a m t (P : Panel a m t) (L : Space P.Labels) (D : Set P.Labels) (X : Set (Site P.r)),
    X ⊆ P.interior →
    (∀ w : Bits (Site P.r),
      (∀ i, lo P.r i ∈ X → hi P.r i ∈ X → w (lo P.r i) = w (hi P.r i)) →
      ∃ b, ∀ v ∈ X, w v = b) →
    (∀ v ∈ X, Together L D (P.touches (ball v 1))) →
      Together L D (P.touches X)

def Band : Prop :=
  ∀ a m t (P : Panel a m t) (L : Space P.Labels) (c : Site P.r) (u : ℕ)
    (D : Set P.Labels), 80 * start a m ≤ u → P.deep c (128*u) → Device.Polarity P.R L →
    P.touches (ring c u (128*u)) ⊆ D →
      Together L D (P.touches (ring c (2*u) (96*u)))

end GroupOptimization.GeneralDeltaIP.WallRegion

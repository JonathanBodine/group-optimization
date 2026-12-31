import GeneralDeltaChallenges.WallRegionBelt

/-! # A bounded diameter for every piece meeting the center -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

def start (a m : ℕ) := 4*(a+m+10)

def reach (a m : ℕ) := start a m * 8^(siteLimit a + 1)

def Hole : Prop :=
  ∀ r (c : Site r) (d n : ℕ) (A : Set (Site r)), A.ncard ≤ n →
    ∃ u, d ≤ u ∧ 8*u ≤ d * 8^(n+1) ∧ Disjoint A (ring c u (8*u))

def Partition : Prop :=
  ∀ a m t (P : Panel a m t) (c : Site P.r) (u : ℕ) (A : Set P.Labels),
    a+1 ≤ u → Disjoint (P.sites A) (ring c u (8*u)) →
      ∃ S T, S ∪ T = A ∧ P.gap c u S T

def Enclosed : Prop :=
  ∀ a m t (P : Panel a m t) (c : Site P.r) (L : Space P.Labels)
    (z : P.Labels → P.Labels) (i : P.Labels),
    P.deep c (reach a m) → Device.Polarity P.R L → QuotientDevice.Clean L z →
    (P.sites (fiber z i)).ncard ≤ siteLimit a → c ∈ P.sites (fiber z i) →
      ∀ v ∈ P.sites (fiber z i), far (reach a m) c v

def Diameter : Prop :=
  ∀ a m t (P : Panel a m t) {M : Type} [Fintype M] (L : Space P.Labels)
    (z : P.Labels → P.Labels) (s : M → P.Labels) (f : Bits P.Labels →ₗ[ZMod 2] Bits M),
    Brick.Model P.R L P.lengths P.steps z s f →
    ∀ i, ∀ c ∈ P.sites (fiber z i), P.deep c (reach a m) →
      ∀ v ∈ P.sites (fiber z i), far (reach a m) c v

end GroupOptimization.GeneralDeltaIP.WallRegion

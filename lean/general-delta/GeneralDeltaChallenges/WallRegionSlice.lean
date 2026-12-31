import GeneralDeltaChallenges.WallRegionBelt

/-! # Fixing the annular constant and cutting the retained labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

def Panel.allowed (P : Panel a m t) (b : ZMod 2) :=
  ∀ h ∈ P.partsUsed, meets P.T P.q h (.inl P.o) → b = 0

def Admissible : Prop :=
  ∀ a m t (P : Panel a m t) (c : Site P.r) (u : ℕ) (S T : Set P.Labels),
    4*(a+m+10) ≤ u → P.deep c (8*u) → P.gap c u S T →
    ∀ x ∈ P.solutions, (∀ e ∉ S ∪ T, P.output x e = 0) →
      ∀ b, (∀ v, P.own v ∈ ring c (3*u) (5*u) → x (.inr v) = b) → P.allowed b

def Slice : Prop :=
  ∀ a m t (P : Panel a m t) (c : Site P.r) (u : ℕ) (S T : Set P.Labels),
    4*(a+m+10) ≤ u → P.deep c (8*u) → P.gap c u S T →
    ∀ x ∈ P.solutions, (∀ e ∉ S ∪ T, P.output x e = 0) →
      ∀ b, (∀ v, P.own v ∈ ring c (3*u) (5*u) → x (.inr v) = b) → P.allowed b →
        S.indicator (P.output x) ∈ P.R

end GroupOptimization.GeneralDeltaIP.WallRegion

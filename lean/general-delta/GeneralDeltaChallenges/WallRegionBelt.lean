import GeneralDeltaChallenges.WallRegionSplit

/-! # A square annulus and a zero strip for a local cut -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

variable {r : ℕ}

def depth (c : Site r) (d : ℕ) : Prop :=
  d+10 ≤ col c ∧ col c+d+10 ≤ 2*r ∧ d+10 ≤ row c ∧ row c+d+10 ≤ r

def Panel.deep (P : Panel a m t) (c : Site P.r) (d : ℕ) : Prop :=
  depth c d ∧ ∀ v, far d c v → v ∈ P.interior

def ring (c : Site r) (j k : ℕ) := {v | far k c v ∧ ¬ far j c v}

def Panel.gap (P : Panel a m t) (c : Site P.r) (u : ℕ) (S T : Set P.Labels) : Prop :=
  (∀ v ∈ P.sites S, far u c v) ∧ (∀ v ∈ P.sites T, ¬ far (8*u) c v)

def Belt : Prop :=
  ∀ r u (c : Site r), 10 ≤ u → depth c (8*u) →
    ∀ w : Bits (Site r),
    (∀ i, lo r i ∈ ring c (2*u) (6*u) → hi r i ∈ ring c (2*u) (6*u) →
      w (lo r i) = w (hi r i)) →
    ∃ b, ∀ v ∈ ring c (2*u) (6*u), w v = b

def Constant : Prop :=
  ∀ a m t (P : Panel a m t) (c : Site P.r) (u : ℕ) (S T : Set P.Labels),
    4*(a+m+10) ≤ u → P.deep c (8*u) → P.gap c u S T →
    ∀ x : Bits (P.F ⊕ Mark P.D), (∀ e ∉ S ∪ T, P.output x e = 0) →
      ∃ b, ∀ v, P.own v ∈ ring c (3*u) (5*u) → x (.inr v) = b

def Annulus : Prop :=
  ∀ a m t (P : Panel a m t) (c : Site P.r) (u : ℕ) (S T : Set P.Labels),
    4*(a+m+10) ≤ u → P.deep c (8*u) → P.gap c u S T →
      Apart P.R S T ∧ Apart (dual P.R) S T

end GroupOptimization.GeneralDeltaIP.WallRegion

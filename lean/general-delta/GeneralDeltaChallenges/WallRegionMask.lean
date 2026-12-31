import GeneralDeltaChallenges.WallRegionSplit

/-! # Direct splits and projection width inside a protected set -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

def Mask (U : Space E) (D A : Set E) :=
  ∀ x ∈ U, ∃ y ∈ U, ∀ e ∈ D, y e = A.indicator x e

def Panel.shields (P : Panel a m t) (D A : Set P.Labels) :=
  A ⊆ D ∧ Disjoint (P.sites A) (P.sites Dᶜ)

def ClosedMask : Prop :=
  ∀ {E : Type} (U : Space E) (D A : Set E),
    Mask U D A ↔ Clique.ClosedOn (project U D) (Subtype.val ⁻¹' A)

def Stable : Prop :=
  ∀ {E : Type} [Fintype E] (U L : Space E) (D A : Set E), Device.Polarity U L →
    A ⊆ D → Apart U A Dᶜ →
    (∀ S, Mask L D S → Mask U A S) ∧ branchWidth (project U A) ≤ branchWidth (project L D)

def Shielded : Prop :=
  ∀ a m t (P : Panel a m t) (L : Space P.Labels) (D A : Set P.Labels),
    Device.Polarity P.R L → P.shields D A →
      (∀ S, Mask L D S → Mask P.R A S) ∧
        branchWidth (project P.R A) ≤ branchWidth (project L D)

def Monochrome : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (r : ℕ) (d : Link r → ℕ)
    (f : Steps d → E) (S : Set E), 2 ≤ r → Injective f →
    copies U f = paths (ZMod 2) (lo r) (hi r) d → Mask U (Set.range f) S →
      Set.range f ⊆ S ∨ Set.range f ⊆ Sᶜ

end GroupOptimization.GeneralDeltaIP.WallRegion

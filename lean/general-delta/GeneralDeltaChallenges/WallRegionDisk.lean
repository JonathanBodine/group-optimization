import GeneralDeltaChallenges.WallRegionAttach

/-! # Connected labels in a disk in either polarity -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

def ball {r : ℕ} (c : Site r) (u : ℕ) := {v | far u c v}

def Together (U : Space E) (D A : Set E) :=
  A ⊆ D ∧ ∀ S, Mask U D S → A ⊆ S ∨ A ⊆ Sᶜ

def Window.related (W : Window P) (e : P.Labels) :=
  e ∈ W.streets ∨ ∃ i : P.F, e.val = Sum.inl i ∧ W.links (P.q i)

def Alignment : Prop :=
  ∀ a m t (P : Panel a m t) (W : Window P) (L : Space P.Labels) (D A : Set P.Labels),
    Device.Polarity P.R L → P.touches W.tiles ⊆ D → A ⊆ D →
    (∀ e ∈ A, W.related e) →
      Together L D A ∧ ∀ w, 1 ≤ w → Brick.height w ≤ W.h → w < branchWidth (project L D)

def Universal : Prop :=
  ∀ a m t (P : Panel a m t) (L : Space P.Labels), 4*(a+m+10) ≤ t → Device.Polarity P.R L →
    Together L Set.univ Set.univ

def Disk : Prop :=
  ∀ a m t (P : Panel a m t) (L : Space P.Labels) (c : Site P.r) (u : ℕ)
    (D : Set P.Labels), 4*(a+m+10) ≤ u → P.deep c (80*u) → Device.Polarity P.R L →
    P.touches (ball c (80*u)) ⊆ D →
      Together L D (P.touches (ball c u)) ∧
        ∀ w, 1 ≤ w → Brick.height w ≤ 8*u → w < branchWidth (project L D)

end GroupOptimization.GeneralDeltaIP.WallRegion

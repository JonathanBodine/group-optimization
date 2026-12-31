import GeneralDeltaChallenges.WallRegionWindow
import GeneralDeltaChallenges.WallRegionOpposite

/-! # Attaching physical factors to the steps of a subwall -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

def Window.sees (W : Window P) (h : P.F) :=
  h ∈ P.partsUsed ∧ ∀ v, v ≠ .inl P.o → meets P.T P.q h v → v ∈ W.nodes

def Window.links (W : Window P) (h : P.F) :=
  W.sees h ∧ ∃ v, v ≠ .inl P.o ∧ meets P.T P.q h v ∧
    (meets P.T P.q h (.inl P.o) →
      ∃ g, W.sees g ∧ meets P.T P.q g (.inl P.o) ∧ ¬ meets P.T P.q g v)

def Attach : Prop :=
  ∀ a m t (P : Panel a m t) (W : Window P) (S : Set P.Labels),
    Mask P.R (P.withinSet W.tiles) S → W.streets ⊆ Sᶜ →
      ∀ i ∈ P.physical S, ¬ W.links (P.q i)

def NearLink : Prop :=
  ∀ a m t (P : Panel a m t) (W : Window P) (c : Site P.r) (u : ℕ),
    4*(a+m+10) ≤ u → P.deep c (8*u) →
    (∀ v, far (8*u) c (P.own v) → v ∈ W.nodes) →
    ∀ h ∈ P.partsUsed, ∀ v, v ≠ .inl P.o → meets P.T P.q h v →
      far u c (P.own v) → W.links h

def AllLink : Prop :=
  ∀ a m t (P : Panel a m t), 4*(a+m+10) ≤ t → ∀ h ∈ P.partsUsed, P.all.links h

end GroupOptimization.GeneralDeltaIP.WallRegion

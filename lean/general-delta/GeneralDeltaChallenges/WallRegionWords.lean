import GeneralDeltaChallenges.WallRegionRoots
import GeneralDeltaChallenges.WallRegionFactor
import GeneralDeltaChallenges.WallRegionRank

/-! # Grounded potentials and physical equations on a rectangular panel -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

def Panel.interior (P : Panel a m t) := middleBox P.r P.x P.y t
def Panel.partsUsed (P : Panel a m t) := touched P.D P.T P.q P.interior
def Panel.own (P : Panel a m t) := owner P.D
def Panel.mapNode (P : Panel a m t) := node P.D P.p P.l

abbrev Panel.labels (P : Panel a m t) := strip P.D P.T P.q P.x P.y t P.l

def Panel.physical (P : Panel a m t) (S : Set P.Labels) : Set P.F :=
  Sum.inl ⁻¹' (Subtype.val '' S)

def Panel.coordinates (P : Panel a m t) :=
  (phys P.F (Steps P.D)).comp (PartialDevice.embed P.labels)

def Panel.output (P : Panel a m t) :=
  (restrictCoords (ZMod 2) P.labels).comp
    (emit P.F (source (lo P.r) P.D) (target (hi P.r) P.D))

def Panel.solutions (P : Panel a m t) := center (dual P.T) {Sum.inr (Sum.inl P.o)}

def Panel.potential (P : Panel a m t) :=
  (read (ZMod 2) P.mapNode).comp (marks P.F (Mark P.D))

def Panel.groups (P : Panel a m t) (S : Set P.Labels) :=
  Brick.hit (Brick.strands P.steps) S

def Grounded : Prop :=
  ∀ a m t (P : Panel a m t), P.solutions.map P.output = P.R ∧ (dual P.T).map P.output = P.R

def StepValues : Prop :=
  ∀ a m t (P : Panel a m t), ∀ x : Bits (P.F ⊕ Mark P.D),
    P.output x ∘ P.steps =
      diff (ZMod 2) (source (lo (12*t)) P.lengths)
        (target (hi (12*t)) P.lengths) (P.potential x)

def PhysicalValues : Prop :=
  ∀ a m t (P : Panel a m t) (S : Set P.Labels)
    (x : Bits (P.F ⊕ Mark P.D)),
    P.coordinates (S.indicator (P.output x)) =
      (P.physical S).indicator (phys P.F (Mark P.D) x)

def Locality : Prop :=
  ∀ a m t (P : Panel a m t), ∀ h ∈ P.partsUsed, ∀ v, v ≠ .inl P.o →
    meets P.T P.q h v → v ∈ Set.range P.mapNode ∧
      ∀ w, w ≠ .inl P.o → meets P.T P.q h w → far a (P.own v) (P.own w)

end GroupOptimization.GeneralDeltaIP.WallRegion

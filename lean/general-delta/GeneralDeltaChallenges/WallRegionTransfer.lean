import GeneralDeltaChallenges.WallRegionDisk
import GeneralDeltaChallenges.QuotientRank

/-! # Independence of compressed lists and their duals -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block QuotientDevice

variable {E M C : Type} {U : Space E} {V : Space M} {t : E → C} {s : M → C}
    {X Y Z : Set C} {S T D : Set E} {f : Bits E →ₗ[ZMod 2] Bits M}

def ZeroOverlap : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (S T : Set E),
    Apart U S T ↔ Grid.overlap U S T = 0

def SameApart : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M)
    (t : E → C) (s : M → C), Same t s U V →
    ∀ X Y : Set C, Disjoint X Y →
      (Apart U (t ⁻¹' X) (t ⁻¹' Y) ↔ Apart V (s ⁻¹' X) (s ⁻¹' Y))

def SameMask : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M)
    (t : E → C) (s : M → C), Same t s U V →
    ∀ X Y : Set C, Mask U (t ⁻¹' X) (t ⁻¹' Y) ↔ Mask V (s ⁻¹' X) (s ⁻¹' Y)

end GroupOptimization.GeneralDeltaIP.WallRegion

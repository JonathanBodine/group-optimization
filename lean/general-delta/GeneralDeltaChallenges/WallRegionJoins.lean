import GeneralDeltaChallenges.WallRegionTransfer
import GeneralDeltaChallenges.WallRegionCells

/-! # A connected union of marks containing the specified inner pieces -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block QuotientDevice

variable {E M C : Type} {U : Space E} {V : Space M} {t : E → C} {s : M → C}
    {X Y Z : Set C} {S T D : Set E} {f : Bits E →ₗ[ZMod 2] Bits M}

def Joins (U : Space E) (t : E → C) (X Y : Set C) :=
  Y ⊆ X ∧ ∀ Z, Mask U (t ⁻¹' X) (t ⁻¹' Z) → Y ⊆ Z ∨ Y ⊆ Zᶜ

def Refocus : Prop :=
  ∀ {E C : Type} [Fintype C] (U : Space E) (t : E → C) (X Y : Set C),
    Joins U t X Y → ∃ Z, Y ⊆ Z ∧ Z ⊆ X ∧ Joins U t Z Z

def Coherent : Prop :=
  ∀ {E C : Type} (U : Space E) (t : E → C) (X : Set C) (A : Set E),
    Together U (t ⁻¹' X) A → Joins U t X (t '' A)

def Components : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E)
    (t : E → C) (s : M → C) (f : Bits E →ₗ[ZMod 2] Bits M),
    QuotientDevice.Clean U t → Shows U t s f → ∀ X Y, Joins U t X Y →
    ∃ Z, Y ⊆ Z ∧ Z ⊆ X ∧ Together (U.map f) (s ⁻¹' Z) (s ⁻¹' Z)

end GroupOptimization.GeneralDeltaIP.WallRegion

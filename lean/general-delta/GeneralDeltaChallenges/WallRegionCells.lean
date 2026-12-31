import GeneralDeltaChallenges.WallRegionDisk

/-! # All the marks of a piece stay together -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block QuotientDevice

variable {E M C : Type} {U : Space E} {V : Space M} {t : E → C} {s : M → C}
    {X Y Z : Set C} {S T D : Set E} {f : Bits E →ₗ[ZMod 2] Bits M}

def Live (V : Space M) := ∀ i, ∃ y ∈ V, y i ≠ 0

def CellMark (V : Space M) (s : M → C) :=
  Live V ∧ ∀ i, Device.Shape V (fiber s i)

def Cells : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E)
    (t : E → C) (s : M → C) (f : Bits E →ₗ[ZMod 2] Bits M),
    QuotientDevice.Clean U t → Shows U t s f → CellMark (U.map f) s

def Triangle : Prop :=
  ∀ {M : Type} (V : Space M) (D A : Set M), Live V → Device.Shape V A → A ⊆ D →
    Together V D A

def Follows : Prop :=
  ∀ {M C : Type} (V : Space M) (s : M → C), CellMark V s →
    ∀ X S, Mask V (s ⁻¹' X) S →
      ∃ Y : Set C, ∀ i ∈ s ⁻¹' X, (i ∈ S ↔ s i ∈ Y)

end GroupOptimization.GeneralDeltaIP.WallRegion

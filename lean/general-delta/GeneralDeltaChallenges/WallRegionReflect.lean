import GeneralDeltaChallenges.WallRegionJoins

/-! # The connected compressed graph and independence on unions of pieces -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block QuotientDevice

variable {E M C : Type} {U : Space E} {V : Space M} {t : E → C} {s : M → C}
    {X Y Z : Set C} {S T D : Set E} {f : Bits E →ₗ[ZMod 2] Bits M}

structure Reflects [Fintype E] [Fintype M] (U : Space E) (V : Space M)
    (t : E → C) (s : M → C) : Prop where
  lives : Live V
  uses : Set.range s ⊆ Set.range t
  joins : ∀ X, Joins U t X X → Together V (s ⁻¹' X) (s ⁻¹' X)
  forward : ∀ X Y, Disjoint X Y → Apart U (t ⁻¹' X) (t ⁻¹' Y) → Apart V (s ⁻¹' X) (s ⁻¹' Y)
  backward : ∀ X Y, Disjoint X Y → Apart (dual U) (t ⁻¹' X) (t ⁻¹' Y) →
    Apart (dual V) (s ⁻¹' X) (s ⁻¹' Y)

def Reflect : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E)
    (t : E → C) (s : M → C) (f : Bits E →ₗ[ZMod 2] Bits M),
    QuotientDevice.Clean U t → Shows U t s f → Reflects U (U.map f) t s

def Whole : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M)
    (t : E → C) (s : M → C), Reflects U V t s → Together U Set.univ Set.univ →
      Together V Set.univ Set.univ

end GroupOptimization.GeneralDeltaIP.WallRegion

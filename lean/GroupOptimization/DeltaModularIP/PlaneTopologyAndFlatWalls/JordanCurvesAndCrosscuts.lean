import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.JordanCurvesAndCrosscutsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

namespace Disk

/-- Lemma 8.11 (Jordan curves and crosscuts). Both sides extend any boundary
homeomorphism. A polygonal crosscut splits a disk into the two specified disks. -/
theorem jordanCurvesAndCrosscuts :
    (∀ C, Curve C → (components Cᶜ).ncard = 2 ∧
      ∀ S ∈ components Cᶜ, frontier S = C ∧
        ∀ f : ↥C ≃ₜ ↥(Metric.sphere (0 : ℂ) 1),
        ∃ g : ↥(closure S) ≃ₜ ↥(Metric.closedBall (0 : ℂ) 1),
          ∀ x : C, ∃ hx : x.val ∈ closure S, (g ⟨x.val,hx⟩).val = (f x).val) ∧
    (∀ (D A B₁ B₂ : Set Sphere) (x y : Sphere), ClosedDisk D → x ≠ y →
      x ∈ frontier D → y ∈ frontier D → Arc A x y → Polygonal A →
      A \ {x,y} ⊆ interior D → Arc B₁ x y → Arc B₂ x y →
      B₁ ∪ B₂ = frontier D → B₁ ∩ B₂ = {x,y} →
      ∃ S₁ S₂, S₁ ≠ S₂ ∧ components (interior D \ A) = {S₁,S₂} ∧
        S₁ ∈ components (A ∪ B₁)ᶜ ∧ S₂ ∈ components (A ∪ B₂)ᶜ ∧
        ClosedDisk (closure S₁) ∧ ClosedDisk (closure S₂) ∧
        frontier (closure S₁) = A ∪ B₁ ∧ frontier (closure S₂) = A ∪ B₂ ∧
        closure S₁ ∪ closure S₂ = D ∧ closure S₁ ∩ closure S₂ = A) :=
  ⟨jordanCurves, crosscuts⟩

end Disk
end GroupOptimization.DeltaModularIP
end

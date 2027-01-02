import GroupOptimization.DeltaModularIP.CylindricalGridsAndTransport.Definitions
import GroupOptimization.DeltaModularIP.GraphicReadouts

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter
open scoped Classical
open PlaneWall (Sphere)

variable {U E F I J O R C : Type} {n : ℕ}

variable {G : Graph U E}

open private longVectors_aux_limit from GroupOptimization.DeltaModularIP.GraphicReadouts

/-- Reversing the orientation used by the binary grid calculations preserves each reading. -/
theorem boundaryTests_aux_difference (a : Bits (GridPoint n)) :
    differences a = Shared.Grid.difference n a := by
  have rev : ∀ x y : ZMod 2, x - y = y - x := by decide
  funext e
  cases e <;> exact rev _ _

theorem boundaryTests_aux_tableCost {E O : Type} (S : BinarySpace (E ⊕ O)) (k : ℕ) :
    starBound S k ↔ Shared.PairRepair.tableCost S k := by
  simp only [starBound, GraphicReadouts.CorrectionBound, GraphicReadouts.CoordinateBasis, ← IsCoordinateBasis.pointwise_iff]
  exact Iff.rfl

end GroupOptimization.DeltaModularIP.Disk
end

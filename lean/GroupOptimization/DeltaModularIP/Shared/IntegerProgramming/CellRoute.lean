import GroupOptimization.DeltaModularIP.Shared.Mark.SpineAndMarkOuter
import GroupOptimization.DeltaModularIP.Shared.Pair.Present

/-! # Restoring both cut orders and reducing distance to two clique statements -/

namespace GroupOptimization.DeltaModularIP.Shared

theorem Wing.markBound : Wing.MarkBound := Mark.bounded Mark.exteriors

theorem Flag.restoreTwo : Flag.RestoreTwo := Wing.viaMarks Wing.markBound

theorem Flag.internalBound : Flag.InternalBound := Block.internalReduction Flag.restoreTwo

/-- The bound is uniform in the number of cells and the ground set. -/
theorem Pair.smallCellDistance :
    open Binary in
    ∀ k b d : ℕ, ∃ a : ℕ, ∀ {ι : Type} [Fintype ι]
      (U J : Submodule (ZMod 2) (ι → ZMod 2)),
      Flag.nonregularity U ≤ k → distance U J ≤ b → Pair.SmallCells J d → regularDistance U ≤ a := Pair.cellComparison Flag.internalBound

theorem Clique.fromCovers :
    open Binary in
    Clique.Covers → Clique.Present := fun h ↦ Pair.cellCase h Flag.internalBound

theorem Clique.cellRoute :
    open Binary in
    Clique.Covers → Clique.Excluded → BoundedDistance := fun h ↦ Pair.cellReduction h Flag.internalBound

end GroupOptimization.DeltaModularIP.Shared

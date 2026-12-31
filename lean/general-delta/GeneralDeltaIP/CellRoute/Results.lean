import GeneralDeltaChallenges.CellRoute
import GeneralDeltaIP.MarkBound.Reduction
import GeneralDeltaIP.MarkGraphStep.Results

/-! # Restoring both cut orders and reducing distance to two clique statements -/

namespace GroupOptimization.GeneralDeltaIP

theorem Wing.markBound : Wing.MarkBound := Mark.bounded Mark.exteriors

theorem Flag.restoreTwo : Flag.RestoreTwo := Wing.viaMarks Wing.markBound

theorem Flag.internalBound : Flag.InternalBound := Block.internalReduction Flag.restoreTwo

theorem Pair.smallCellDistance : Pair.SmallCellDistance := Pair.cellComparison Flag.internalBound

theorem Clique.fromCovers : Clique.FromCovers := fun h ↦ Pair.cellCase h Flag.internalBound

theorem Clique.cellRoute : Clique.CellRoute := fun h ↦ Pair.cellReduction h Flag.internalBound

end GroupOptimization.GeneralDeltaIP

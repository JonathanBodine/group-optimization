import GeneralDeltaChallenges.MarkReduction

/-! # Consequences of the binary internal minor bound -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP

open Binary

/-- The bound is uniform in the number of cells and the ground set. -/
def Pair.SmallCellDistance : Prop :=
  ∀ k b d : ℕ, ∃ a : ℕ, ∀ {ι : Type} [Fintype ι]
    (U J : Submodule (ZMod 2) (ι → ZMod 2)),
    Flag.nonregularity U ≤ k → distance U J ≤ b → Pair.SmallCells J d → regularDistance U ≤ a

def Clique.FromCovers : Prop := Clique.Covers → Clique.Present

def Clique.CellRoute : Prop := Clique.Covers → Clique.Excluded → BoundedDistance

end GroupOptimization.GeneralDeltaIP

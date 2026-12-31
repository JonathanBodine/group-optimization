import GeneralDeltaChallenges.CellMinor
import GeneralDeltaChallenges.FlagInternal
import GeneralDeltaChallenges.CellOrder

/-! # Distance to regularity through bounded cells -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Pair

open Finset Matrix Module Binary Function
open scoped Classical

/-- The kernel is a nearby space, not necessarily a subspace or superspace. -/
def CellComparison : Prop :=
  Flag.InternalBound →
  ∀ k b d : ℕ, ∃ a : ℕ, ∀ {ι : Type} [Fintype ι]
    (U J : Submodule (ZMod 2) (ι → ZMod 2)),
    Flag.nonregularity U ≤ k → distance U J ≤ b → SmallCells J d → regularDistance U ≤ a

/-- An alternative to the general join estimate in the large-clique case. -/
def CellCase : Prop := Clique.Covers → Flag.InternalBound → Clique.Present

def CellReduction : Prop :=
  Clique.Covers → Flag.InternalBound → Clique.Excluded → BoundedDistance

end GroupOptimization.GeneralDeltaIP.Pair

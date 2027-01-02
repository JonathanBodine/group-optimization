import GroupOptimization.DeltaModularIP.Shared.Clique.External
import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Assembly
import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.CellRoute
import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Fractional
import GroupOptimization.DeltaModularIP.Shared.Pricing.NarrowRoute
import GroupOptimization.DeltaModularIP.Shared.Terminal.Align

/-! # Proved implications with conclusion SolvableForAllBounds

The hypotheses of these theorems are explicit. The general theorem
itself remains open. Import individual leaves for independent work.
-/

namespace GroupOptimization.DeltaModularIP.Shared

theorem Pricing.BinarySolver.remaining (h : Pricing.BinarySolver) : Pricing.Remaining :=
  fun D hD a ↦ (Pricing.pricingEquivalence D D a).1.mp
    (h D D (by omega) (by omega) a)

/-- The fixed-cap comparison route with the two algorithmic extensions. -/
theorem assembly :
    BoundedDistance → Pricing.Remaining →
      SolvableForAllBounds ∧ (∀ D : ℕ, 1 ≤ D → ReplayableAt D) ∧ (∀ D, FractionalAt D) := by
  intro bound price
  have solve : SolvableForAllBounds := by
    apply Pricing.narrowRoute
    intro D hD
    obtain ⟨a,ha⟩ := boundedDistanceAt_iff_kernels D |>.mp (bound D (by omega))
    exact ⟨a,ha,price D hD a⟩
  exact ⟨solve,fun D hD ↦ (replayEquivalence D).mpr (solve D hD),solve.fractional⟩

end GroupOptimization.DeltaModularIP.Shared

/-! # Assemble the fixed-cap theorem directly from the remaining inputs -/


/-! # The large-clique case and the resulting reduction -/

namespace GroupOptimization.DeltaModularIP.Shared

namespace Clique

theorem recover : Recover :=
  recover_of_poles physicalPoles makeSeam poleRank parentRanks pastingIndependent arrange

theorem covers : Covers := parentRoute triangle recover

theorem present : Present := fromCovers covers

theorem lastCase :
    Clique.Excluded → BoundedDistance := cellRoute covers

end Clique

end GroupOptimization.DeltaModularIP.Shared

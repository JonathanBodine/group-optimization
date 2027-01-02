import GroupOptimization.DeltaModularIP.Shared.Blocks.Setup
import GroupOptimization.DeltaModularIP.Shared.Torso.Route
import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Assembly
import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.PricingReductions
import GroupOptimization.DeltaModularIP.Shared.Wall.Selection
import GroupOptimization.DeltaModularIP.Shared.WallGraph.Ground

/-! # A uniform regular comparison at every fixed determinant bound

This endpoint is existential. It uses the finite wall argument for the
distance estimate. None of the pricing or witness recovery results
is a premise of the comparison theorem.
-/

namespace GroupOptimization.DeltaModularIP.Shared

theorem Torso.config : Torso.Config := Blocks.configurations

theorem Rings.configurations : Rings.Configurations := Torso.place Torso.config

theorem ReturnTest.placement : ReturnTest.Place := Rings.place Rings.configurations

theorem Exterior.findSite : Exterior.FindSite := ReturnTest.locate ReturnTest.placement

theorem PairRepair.locate : PairRepair.Locate := Exterior.locateByTests Exterior.findSite

theorem WallGraph.secondCompression : WallGraph.SecondCompression :=
  PairRepair.toSecond PairRepair.locate

theorem Wall.crossing : Wall.Crossing := WallGraph.toCrossing WallGraph.secondCompression

theorem Clique.excluded : Clique.Excluded := Wall.exclusion Wall.crossing

/-- A fixed cap bounds the distance of every saturated binary reduction
to a regular space on the same labels. -/
theorem boundedDistance : BoundedDistance := Clique.lastCase Clique.excluded

end GroupOptimization.DeltaModularIP.Shared

/-! # Consequences of the uniform comparison

The restoration implications follow with a constant depending just on
the cap. These corollaries place no residual restriction on the minors.
-/

namespace GroupOptimization.DeltaModularIP.Shared

theorem afterComparison :
    Pricing.Remaining →
      SolvableForAllBounds ∧ (∀ D : ℕ, 1 ≤ D → ReplayableAt D) ∧ (∀ D, FractionalAt D) := assembly boundedDistance

end GroupOptimization.DeltaModularIP.Shared

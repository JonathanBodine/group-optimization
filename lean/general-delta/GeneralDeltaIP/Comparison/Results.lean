import GeneralDeltaIP.BlocksSetup.Results
import GeneralDeltaIP.TorsoRoute.Results
import GeneralDeltaIP.Three.Assembly
import GeneralDeltaIP.Cap.Bounds

/-! # A uniform regular comparison at every fixed determinant bound

This endpoint is existential. It uses the finite wall argument for the
distance estimate. None of the pricing or witness recovery results
is a premise of the comparison theorem.
-/

namespace GroupOptimization.GeneralDeltaIP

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

end GroupOptimization.GeneralDeltaIP

import GeneralDeltaChallenges.WallGraphFirst
import GeneralDeltaIP.WallGraphPair.Results
import GeneralDeltaIP.WallSequence.Results

/-! # The first compression with an uncrossed compass -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Compass

theorem flatSelection : FlatSelection := fromWall (@Spokes) (firstCompression twin)

theorem regionSelection : RegionSelection := WallGraph.choose (@Spokes) flatSelection

theorem displaySelection : DisplaySelection := WallRegion.first (@Spokes) regionSelection

theorem compressed : Compressed := beginFromGraph (@Spokes) displaySelection

theorem firstStep : FirstStep := RationalWall.firstStep _ compressed

theorem repeated : Repeated := (Wall.thresholds _).mp firstStep

theorem toCrossing : ToCrossing := Wall.combine _ firstStep

theorem toDistance : ToDistance := fun next ↦ Wall.crossingDistance (toCrossing next)

theorem firstRoute : FirstRoute := fun next ↦ Wall.crossingRoute (toCrossing next)

end GroupOptimization.GeneralDeltaIP.WallGraph

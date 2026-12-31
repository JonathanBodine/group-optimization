import GeneralDeltaIP.WallGraphSimple.Results
import GeneralDeltaIP.WallGraphModel.Results
import GeneralDeltaIP.WallGraphCorridors.Results
import GeneralDeltaIP.WallGraphDraw.Results
import GeneralDeltaIP.WallGraphEdges.Results
import GeneralDeltaIP.WallGraphFork.Results
import GeneralDeltaIP.WallGraphTravel.Results

/-! # A wide graphic projection contains a wall on its original vertices and edges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}

theorem fork : Fork := fork_of_travel travel traceWalk

theorem arms : Arms := arms_of_fork fork

theorem corridors : Corridors := corridors_of_arms arms

theorem realize : Realize := realize_of_edges travel edges

theorem extract : Extract := by
  intro s
  obtain ⟨w,model⟩ := wallModel s
  refine ⟨w,?_⟩
  intro M V _ _ a b X wide
  obtain ⟨R,hr⟩ := model a b X wide
  obtain ⟨simple,thin⟩ := simpleWall s
  obtain ⟨o,C,chosen⟩ := corridors a b X _ _ R thin hr
  exact realize a b X _ _ o C simple chosen

end GroupOptimization.GeneralDeltaIP.WallGraph

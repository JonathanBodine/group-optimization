import GeneralDeltaChallenges.WallGraphWall
import GeneralDeltaIP.WallGraphRoute.Results
import GeneralDeltaIP.WallGraphExtract.Results

/-! # From subwalls to the first compression -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Compass

theorem fromWall : FromWall := by
  intro Q given p
  obtain ⟨h,get⟩ := given p
  refine ⟨h,?_⟩
  intro r
  obtain ⟨s,seek⟩ := get r
  obtain ⟨w,find⟩ := extract (2*s+1)
  refine ⟨w,?_⟩
  intro M V _ _ a b X live miss wide
  exact seek _ (by omega) (by omega) a b X live miss (find a b X wide).some

theorem viaWall : ViaWall := fun Q get ↦ route (@Q) (fromWall (@Q) get)

end GroupOptimization.GeneralDeltaIP.WallGraph

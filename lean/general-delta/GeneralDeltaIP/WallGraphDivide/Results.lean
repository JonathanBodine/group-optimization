import GeneralDeltaIP.WallGraphCompass.Results
import GeneralDeltaIP.WallGraphGround.Results
import GeneralDeltaIP.WallGraphConfine.Results
import GeneralDeltaIP.WallGraphSeparate.Results

/-! # Passing from two dividing subwalls to two separate compasses -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem fromPair : FromPair := by
  intro pair p
  obtain ⟨k,get⟩ := pair p
  refine ⟨k,?_⟩
  intro r
  obtain ⟨s₀,find⟩ := get r
  refine ⟨s₀,?_⟩
  intro s big odd M V _ _ a b X live lacks W
  obtain ⟨D,g,R,bound,high,large,parity,apart,info⟩ := find s big odd a b X live lacks W
  have inD (i) := ground a b X g (R i) D high parity (info i).2.2.1
  have cut (i) := confine a b X s g W (R i) D (inD i) (info i).1 (info i).2.1
    (info i).2.2.2.1
  refine ⟨D,fun i ↦ yard (R i) D,fun i ↦ outline (R i),bound,?_,?_⟩
  · exact separate a b X s g g W _ _ D (inD 0) (inD 1) (info 0).1 (info 1).1
      (cut 0) (cut 1) apart
  exact fun i ↦ ⟨(inD i).zone,enclose a b X g (R i) D r high parity large
    (info i).2.2.1 (info i).2.2.2.2⟩

theorem pairRoute : PairRoute := fun pair ↦ compassRoute (fromPair pair)

end GroupOptimization.GeneralDeltaIP.WallGraph

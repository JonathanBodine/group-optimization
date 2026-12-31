import GeneralDeltaChallenges.GraphDistanceIP
import GeneralDeltaIP.PathClass.Results
import GeneralDeltaIP.PathPlacement.Results
import GeneralDeltaIP.GraphRecoverIP.Results

/-! # Finding the unknown graph and solving the integer program -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverGraph

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Gain.Reading Saturation Actual
open scoped Classical

theorem recovery : Recovery := PathClass.budget PathPlacement.program

theorem graphicDistanceIP : GraphicDistanceIP :=
  fun D b h ↦ nearIP b (limit b) (recovery b) D h

end GroupOptimization.GeneralDeltaIP.RecoverGraph

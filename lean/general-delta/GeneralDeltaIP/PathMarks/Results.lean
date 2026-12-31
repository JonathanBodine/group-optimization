import GeneralDeltaIP.PathLeaf.Results
import GeneralDeltaIP.PathJoin.Results

/-! # Assembling marked trees using pairwise covers -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathMarks

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube
open scoped Classical

theorem join_ok : Join := join_of exists_leaf

end GroupOptimization.GeneralDeltaIP.PathMarks

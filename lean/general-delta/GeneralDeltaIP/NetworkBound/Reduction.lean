import GeneralDeltaChallenges.NetworkReduction
import GeneralDeltaIP.NetworkBound.Results
import GeneralDeltaIP.ForcedBoard.Reduction
import GeneralDeltaIP.BoardMesh.Results

/-! # From a mesh network construction to physical feedback -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

theorem networkReduction : NetworkReduction := by
  intro build p a
  obtain ⟨q,exclude⟩ := networkBound p a
  obtain ⟨b,s,hs,make⟩ := build a (p+a+1) q (by omega)
  refine ⟨b,s,hs,?_⟩
  intro I V _ _ f R pack lim persistent fence
  obtain ⟨M,stable⟩ := boardMesh f R s b 78 hs fence
  exact exclude f pack lim (make f R lim persistent M stable)

theorem meshFeedback : MeshFeedback := fun build ↦
  criticalReduction (pathReduction (boardReduction (networkReduction build)))

end GroupOptimization.GeneralDeltaIP.Flow

import GeneralDeltaIP.MeshArrangement.Results
import GeneralDeltaIP.OneNetwork.Results
import GeneralDeltaIP.NetworkBound.Reduction

/-! # Bounded physical feedback in a signed directed lift -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

theorem meshNetwork : MeshNetwork := by
  intro a k q pos
  obtain ⟨l,t,make⟩ := oneNetwork a q
  obtain ⟨b,s,hs,arr⟩ := meshArrangement k l t pos
  exact ⟨b,s,hs,fun f R lim stable M fixed ↦ make f k lim (arr f R stable M fixed)⟩

theorem noBoard : NoBoard := networkReduction meshNetwork

theorem longPath : LongPath := boardReduction noBoard

theorem noCenter : NoCenter := pathReduction longPath

theorem physicalFeedback : PhysicalFeedback := criticalReduction noCenter

end GroupOptimization.GeneralDeltaIP.Flow

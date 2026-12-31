import GeneralDeltaChallenges.LinkagePrepare
import GeneralDeltaIP.LinkageStrip.Results
import GeneralDeltaIP.UniqueWidth.Results

/-! # Clearing a strip unconditionally -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Linkage

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal Exterior Strip Relations Block

theorem prepare : Prepare := by
  intro h
  obtain ⟨w,change⟩ := clearObservations Strip.uniqueWidth h
  refine ⟨w,?_⟩
  intro F M J _ _ _ T D H R q small dis apart
  obtain ⟨C,sub,same,bound⟩ := change T D H R q small dis apart
  exact ⟨C,sub,same,bound,fun a b A B L ↦ clearedCut T D H R C q w a b A B L bound⟩

end GroupOptimization.GeneralDeltaIP.Linkage

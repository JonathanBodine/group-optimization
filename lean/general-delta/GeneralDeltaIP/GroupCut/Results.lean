import GeneralDeltaIP.GroupStable.Results
import GeneralDeltaIP.GroupExposure.Results
import GeneralDeltaIP.GroupPinned.Results

/-! # A cut of order at most twice the number of groups -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

theorem pureCut : PureCut := by
  intro E M I _ _ _ T L s r g C even mx grp all faith minimal
  apply exposure T _ _ faith
  intro D dis iso
  obtain ⟨L',g',gr,act,same,stable⟩ :=
    stabilize T L s r g C even mx grp all minimal D dis
  exact pinnedRank T L' s r g' C even mx gr act D (by rwa [same]) stable (by rwa [same])

end GroupOptimization.GeneralDeltaIP.Relations

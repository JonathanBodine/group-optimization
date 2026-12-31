import GeneralDeltaChallenges.FenceObstruction
import GeneralDeltaIP.ForcedBoard.Results
import GeneralDeltaIP.MarkedLinks.Reduction

/-! # Reducing the long-path obstruction to a single anchored fence -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

theorem boardReduction : BoardReduction := by
  intro bad p a
  obtain ⟨b,s,hs,ban⟩ := bad p a
  obtain ⟨d,large,get⟩ := forcedBoard p b s hs
  refine ⟨d,by omega,?_⟩
  intro V I _ _ f R pack lim L A path sub _ linked anc stable
  exact ban f R pack lim (stable.mono large.le) (get f R pack L A path sub linked anc)

end GroupOptimization.GeneralDeltaIP.Flow

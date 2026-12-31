import GeneralDeltaChallenges.ExcludedRoute
import GeneralDeltaIP.CliqueRecover.Assembly
import GeneralDeltaIP.CliquePhysical.Results
import GeneralDeltaIP.CliqueArrange.Results
import GeneralDeltaIP.CliqueParentsRank.Results
import GeneralDeltaIP.CliqueMain.Results

/-! # The large-clique case and the resulting reduction -/

namespace GroupOptimization.GeneralDeltaIP

namespace Clique

theorem recover : Recover :=
  recover_of_poles physicalPoles makeSeam poleRank parentRanks pastingIndependent arrange

theorem covers : Covers := parentRoute triangle recover

theorem present : Present := fromCovers covers

theorem lastCase : LastCase := cellRoute covers

end Clique

theorem excludedRoute : ExcludedRoute :=
  fun rare price ↦ (assembly (Clique.lastCase rare) price).1

end GroupOptimization.GeneralDeltaIP

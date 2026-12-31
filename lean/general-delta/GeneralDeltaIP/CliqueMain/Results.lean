import GeneralDeltaChallenges.CliqueMain
import GeneralDeltaIP.TerminalResult.Core
import GeneralDeltaIP.CellRoute.Results
import GeneralDeltaIP.Main

/-! # Assemble the fixed-cap theorem directly from the remaining inputs -/

namespace GroupOptimization.GeneralDeltaIP

theorem Clique.structural : Clique.Structural :=
  fun recover ↦ Clique.cellRoute (Terminal.parentOnly recover)

theorem parentRoute : ParentRoute :=
  fun recover excluded price ↦ (assembly (Clique.structural recover excluded) price).1

end GroupOptimization.GeneralDeltaIP

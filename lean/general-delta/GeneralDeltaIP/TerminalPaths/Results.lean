import GeneralDeltaIP.TerminalPaths.Basic
import GeneralDeltaIP.TerminalMatching.Results

/-! # Disjoint terminal paths and the four-bit case -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

theorem pathsOrBlock : PathsOrBlock :=
  Connections.paths_of_link linkOrSeparate

theorem fourPaths : FourPaths := Connections.four_of_paths pathsOrBlock

end GroupOptimization.GeneralDeltaIP.Terminal

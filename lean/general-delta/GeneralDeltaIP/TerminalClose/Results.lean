import GeneralDeltaIP.TerminalClose.Reduction
import GeneralDeltaIP.TerminalSpokes.Results

/-! # A rank-four separated side gives four independent spokes -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

theorem smallCut : SmallCut := smallCut_of_fourSpokes fourSpokes

end GroupOptimization.GeneralDeltaIP.Terminal

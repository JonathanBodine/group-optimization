import GeneralDeltaIP.TerminalFanStep.Basic
import GeneralDeltaIP.TerminalFan.Results

/-! # The induction step for short shores -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

theorem crossStep : CrossStep := crossStep_of_fan chooseFan fanOrCross

end GroupOptimization.GeneralDeltaIP.Terminal

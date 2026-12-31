import GeneralDeltaIP.SignalCompose.Basic
import GeneralDeltaIP.SignalAppend.Basic
import GeneralDeltaIP.SignalEvaluate.Results

/-! # Composing schedules when the intermediate state is unique -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem appendRuns : Append := appendRuns_of_split splitSum

theorem compose : Compose := compose_of_append offsetTimes appendRuns

end GroupOptimization.GeneralDeltaIP.Signal

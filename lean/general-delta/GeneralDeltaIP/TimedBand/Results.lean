import GeneralDeltaIP.TimedBand.Basic
import GeneralDeltaIP.TimedData.Results

/-! # Realizing every finite occurrence table in a repeated block -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Timed

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem readBand : ReadBand := readBand_of_pullback pullback

end GroupOptimization.GeneralDeltaIP.Timed

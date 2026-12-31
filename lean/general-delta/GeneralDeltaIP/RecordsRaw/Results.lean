import GeneralDeltaIP.RecordsRaw.Basic
import GeneralDeltaIP.RecordsTrim.Results
import GeneralDeltaIP.RecordsSample.Results

/-! # Simultaneous selection before homogenizing the comparisons -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Records

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem sample : Sample := sampleOf chooseSeries

theorem raw : Raw := rawOf trim sample

end GroupOptimization.GeneralDeltaIP.Records

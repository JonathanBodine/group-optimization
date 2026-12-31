import GeneralDeltaIP.RecordsSelect.Basic
import GeneralDeltaIP.RecordsRaw.Results
import GeneralDeltaIP.RecordsOrder.Results
import GeneralDeltaIP.RecordsChoose.Results

/-! # Two ordered lists with fixed comparisons in both directions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Records

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem selectRecords : Select := selectOf raw arrange filterGaps finish

end GroupOptimization.GeneralDeltaIP.Records

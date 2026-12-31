import GeneralDeltaIP.SegmentsLayout.Basic
import GeneralDeltaIP.SegmentsRounds.Results
import GeneralDeltaIP.SegmentsSeparated.Results
import GeneralDeltaIP.SegmentsSelect.Results

/-! # The two readings can be placed consecutively on compatible tracks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Segments

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem separated : Separated := separatedOf earlyLate

theorem selectSegments : Select := selectOf earlyLate

theorem layouts : Layouts := layoutsOf common separated selectSegments

end GroupOptimization.GeneralDeltaIP.Segments

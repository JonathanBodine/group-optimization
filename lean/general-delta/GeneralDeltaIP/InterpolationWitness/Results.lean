import GeneralDeltaIP.InterpolationWitness.Basic
import GeneralDeltaIP.InterpolationTruncate.Results
import GeneralDeltaIP.InterpolationCover.Results
import GeneralDeltaIP.InterpolationLocal.Results

/-! # A bounded certificate for excessive sparse rank cost -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem failedRow : FailedRow := failedRow_of_rank codeRank unionBound

theorem localWitness : LocalWitness := localWitness_of_failure failedRow unionBound

theorem rowWitness : RowWitness := rowWitness_of_tests farOrCover coverBasis localWitness

theorem truncateExists : TruncateExists := truncateExists_of_union unionBound

theorem restoreColumns : RestoreColumns := restoreColumns_of_union unionBound

theorem smallWitness : SmallWitness :=
  smallWitness_of_rows rowWitness truncateExists restoreColumns

end GroupOptimization.GeneralDeltaIP.Interpolation

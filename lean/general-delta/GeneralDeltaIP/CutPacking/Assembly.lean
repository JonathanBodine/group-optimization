import GeneralDeltaIP.CriticalCover.Results
import GeneralDeltaIP.CriticalSpacing.Results
import GeneralDeltaIP.SafeThresholds.Results
import GeneralDeltaIP.ShortGaps.Results
import GeneralDeltaIP.IntervalPins.Results
import GeneralDeltaIP.GapRestriction.Results
import GeneralDeltaIP.StripReduction.Results
import GeneralDeltaIP.CutReduction.Results
import GeneralDeltaIP.CornerReduction.Results

/-!
# Cut packing and the cographic table estimate

All bounds here are uniform over the underlying finite sets. The
proof does not require choosing a subsequence of counterexamples.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

theorem criticalCover : CriticalCover := coverReduction criticalSpacing

theorem shortGaps : ShortGaps := gapReduction criticalCover safeThresholds

theorem cutPacking : CutPacking := stripReduction intervalPins gapRestriction shortGaps

theorem cornerPacking : CornerPacking := cutReduction cutPacking

theorem cographicReduction : CographicReduction := fun cuts ↦ cornerReduction (cutReduction cuts)

theorem cographicTables : CographicTables := cornerReduction cornerPacking

end GroupOptimization.GeneralDeltaIP.Packing

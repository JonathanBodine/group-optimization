import GeneralDeltaIP.PhysicalFeedback.Results
import GeneralDeltaIP.MixedPinning.Results
import GeneralDeltaIP.WingSwitch.Results

/-! # Pinning private blocks and splitting in the mixed system -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

theorem wingPin : WingPin := pinWings physicalFeedback

theorem mixedSplitting : MixedSplitting := mixedReduction wingPin

end GroupOptimization.GeneralDeltaIP.Flow

import GeneralDeltaIP.Centered.Transfer
import GeneralDeltaIP.MarkedWidth.Results
import GeneralDeltaIP.TraceCenter.Results
import GeneralDeltaIP.ThinPacking.Assembly

/-! # The two circuit packing inputs suffice for all gain ranks -/

namespace GroupOptimization.GeneralDeltaIP.Gain

theorem centeredReduction : CenteredReduction := transfer_width markedWidth traceCenter

theorem packingInputs : PackingInputs := fun pos marked ↦
  splittingViaPacking pos (centeredReduction marked)

theorem withGuide_of_packing (pos : PositivePacking) (marked : CenteredPacking)
    (D k a : ℕ) (hD : 0 < D) : WithGuide D k a :=
  withGuide_of_splitting (packingInputs pos marked).1 D k a hD

end GroupOptimization.GeneralDeltaIP.Gain

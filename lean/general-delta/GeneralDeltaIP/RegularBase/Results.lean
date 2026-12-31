import GeneralDeltaIP.RegularBase.Base
import GeneralDeltaIP.ReadingProgram.Results
import GeneralDeltaIP.WingSpace.Results

/-! # Pricing a regular factor together with supplied signed readings -/

namespace GroupOptimization.GeneralDeltaIP.Gain

theorem regularSigned : RegularSigned := by
  intro D g k pos
  exact Reading.withWings regularDisplay 0 D pos
    (fun N X _ h ↦ Flow.wingRegular 0 N X h) (regularBase D) g k

end GroupOptimization.GeneralDeltaIP.Gain

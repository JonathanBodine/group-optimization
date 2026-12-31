import GeneralDeltaIP.PairPricing.Results
import GeneralDeltaIP.DisplayTransfer.Results
import GeneralDeltaIP.PairRepresentation.Results
import GeneralDeltaIP.MixedSplitting.Results

/-! # Pricing near a displayed direct sum of signed factors -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module Cap
open scoped Classical

open GroupOptimization.GeneralDeltaIP.Flow

theorem mixedTransfer : MixedTransfer := by
  intro E F s q D hd left right first second
  have restrict : RestrictClosed (PureAny q) := by
    intro N h T fit B
    obtain ⟨A,fit⟩ := fit
    exact ⟨A,pureRestriction q A T fit B⟩
  exact displayTransfer _ (Mixed s q) D hd
    (pairRepresentation E F _ _ D left right (wingRestriction s) restrict)
    (mixedSplitting s q)
    (fun g ↦ pairPricing E F D g (first g) (second g))

end GroupOptimization.GeneralDeltaIP.Gain

import GeneralDeltaIP.MixedPinning.Rejoin
import GeneralDeltaIP.MixedPinning.Wing
import GeneralDeltaIP.ParallelPacking.Results
import GeneralDeltaIP.UnitRadius.Results
import GeneralDeltaIP.PureWire.Results
import GeneralDeltaIP.WingSpace.Results

/-! # On a bounded partition only the flow side needs extra pins -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open Gain

theorem mixedCopies : MixedCopies :=
  fun s q ↦ parallelCopies _ _ (wingCopies s) (pureCopies q)

theorem mixedRestriction : MixedRestriction := by
  intro s q
  apply parallelRestriction _ _ (wingRestriction s)
  rintro N h T ⟨A,fit⟩ F
  exact ⟨A,pureRestriction q A _ fit F⟩

theorem wordPinReduction : WordPinReduction := by
  intro pin s q c
  obtain ⟨R,_,radius⟩ := unitRadius c
  obtain ⟨K,small⟩ := pin_display pin s c
  refine ⟨R,K,?_⟩
  intro N h T fit one lim
  obtain ⟨B,sep,left,A,right⟩ := parallel_of_fit fit
  obtain ⟨⟨oneB,limB⟩,⟨oneC,limC⟩⟩ := sep.sides one lim
  obtain ⟨Z,size,reg⟩ := small _ left oneB limB
  obtain ⟨V,inst,D,rep,gr,pack⟩ := pure_of_fit right
  obtain ⟨ground,_⟩ := radius D _ _ rep gr oneC limC
  refine ⟨Z.image (B.orderEmbOfFin rfl),card_image_le.trans size,?_⟩
  exact sep.regularized _ (by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact B.orderEmbOfFin_mem rfl j) ((fits_sdiff B Z).mp reg)
    (PureWire.fit ⟨V,inst,D,rep,ground,pack⟩)

end GroupOptimization.GeneralDeltaIP.Flow

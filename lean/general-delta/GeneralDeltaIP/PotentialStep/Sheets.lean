import GeneralDeltaIP.PotentialStep.Restriction
import GeneralDeltaIP.NestedFits.Results
import GeneralDeltaIP.SheetLift.Results
import GeneralDeltaIP.WiredSheet.Long
import GeneralDeltaIP.RaiseSheet.Results

/-!
# Interior faces of the bounded-distance potential family

Contract the zero coordinates first. A short negative walk in the
resulting graph permits a bounded reduction of the packing parameter.
If no such walk exists, use the padded balanced sheets.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module Cap
open scoped Classical

theorem potentialSheets : PotentialSheets := by
  intro q A d
  obtain ⟨l,K,high⟩ := longSheets d (q+1) A
  refine ⟨l,A+1,K,?_⟩
  intro N h T fit F face
  obtain ⟨V,t,D,B,rep,gr,pack⟩ := (wired_of_fit fit).restrict F
  by_cases short : D.graph.Short univ K
  · obtain ⟨S,size,fit'⟩ := potentialShort D _ B rep gr pack short
    exact Or.inl ⟨S.image (F.orderEmbOfFin rfl),card_image_le.trans size,
      (fits_sdiff F S).mp fit'.fit⟩
  obtain ⟨y,hy⟩ := face
  obtain ⟨model⟩ := high D _ B rep gr ⟨_,hy.restrict _ rfl⟩ pack short
  exact Or.inr (raiseSheet T F model)

theorem potentialStep : PotentialStep := by
  intro q A a d hd split lower
  apply sheetLift _ _ _ _ hd (potentialRestriction (q+1) A) _ lower (potentialSheets q A d)
  obtain ⟨B,hB,cut⟩ := split
  exact ⟨B,hB,fun T W rank frame fit ↦ cut T W rank frame ⟨A,fit⟩⟩

end GroupOptimization.GeneralDeltaIP.Gain

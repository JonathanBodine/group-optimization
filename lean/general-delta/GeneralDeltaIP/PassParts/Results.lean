import GeneralDeltaChallenges.PassParts
import GeneralDeltaIP.MixedSplitting.Results
import GeneralDeltaIP.FlexLift.Results
import GeneralDeltaIP.WireOrientation.Sign

/-! # From a bounded packing to conformal splitting

Apply the transfer on the unsigned union support, then use sign closure
of its target. For private wings, pinning a display reaches cap one.
-/

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Gain GroupOptimization.GeneralDeltaIP.Flow
open Gain.Wiring.Orientation
open private regular from GeneralDeltaIP.WireOrientation.Sign

private theorem signedTU : SignedClosed TUFamily := by
  intro N h T fit s signs
  exact regular fit signs

theorem wings : Wings := by
  intro q
  exact ⟨wingCopies q,wingRestriction q,fun c ↦
    ⟨TUFamily,signedTU,pin_display wingPin q c,fun a d _ ↦ regularPart a d⟩⟩

theorem pinParts : PinParts := by
  rintro P Q c restrict sign ⟨K,transfer⟩
  refine ⟨K,?_⟩
  intro N h m T fit z hz f part A size
  let F := unionSupport f A
  obtain ⟨one,lim⟩ := union_restricted hz part A size
  obtain ⟨Z,small,remaining⟩ := transfer _ (restrict _ fit F) one lim
  let S := Z.image (F.orderEmbOfFin rfl)
  have keep : Fits Q (restrictCols (F \ S) T) := (fits_sdiff F Z).mp remaining
  refine ⟨S,card_image_le.trans small,?_⟩
  intro σ hs
  exact sign _ keep (σ ∘ (F \ S).orderEmbOfFin rfl) (fun i ↦ hs _)

theorem splitting : Splitting := by
  intro P adm a d hd
  refine pinnedReduction P a d adm.copies ?_
  intro c
  obtain ⟨Q,sign,pass,flex⟩ := adm.transfer c
  exact ⟨Q,pinParts P Q c adm.restrict sign pass,flexLift Q a d hd (flex a d hd)⟩

end GroupOptimization.GeneralDeltaIP.Terrain

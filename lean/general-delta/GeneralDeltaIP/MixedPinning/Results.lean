import GeneralDeltaIP.MixedPinning.Words
import GeneralDeltaIP.PotentialPinning.Results
import GeneralDeltaIP.WingSwitch.Results

/-!
# Conformal splitting for signed potentials and private signed flows

The geometric step can use any proof of the zero-pinning theorem.
The last implication specializes to the physical feedback route.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open Gain

theorem mixedPinning : MixedPinning := by
  intro pin s q c
  obtain ⟨R,K,uniform⟩ := wordPinReduction pin s q c
  refine ⟨R,K,?_⟩
  intro N h m T fit z hz f part A size
  let F := unionSupport f A
  obtain ⟨one,lim⟩ := union_restricted hz part A size
  obtain ⟨Z,small,wire⟩ := uniform _ (mixedRestriction s q _ fit F) one lim
  let S := Z.image (F.orderEmbOfFin rfl)
  have keep : Fits (Potential q R) (restrictCols (F \ S) T) := (fits_sdiff F Z).mp wire
  refine ⟨S,card_image_le.trans small,?_⟩
  intro σ hs
  exact potentialSign q R _ keep (σ ∘ (F \ S).orderEmbOfFin rfl) (fun i ↦ hs _)

theorem mixedReduction : MixedReduction := by
  intro pin s q a d hd
  refine pinnedReduction _ _ _ (mixedCopies s q) ?_
  intro c
  obtain ⟨R,reduce⟩ := mixedPinning pin s q c
  exact ⟨Potential q R,reduce,potentialLift q R a d hd⟩

theorem feedbackSplitting : FeedbackSplitting :=
  fun feedback ↦ mixedReduction (pinWings feedback)

end GroupOptimization.GeneralDeltaIP.Flow

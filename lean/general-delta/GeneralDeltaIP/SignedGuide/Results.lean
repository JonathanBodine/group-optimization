import GeneralDeltaIP.ApplyPath.Short
import GeneralDeltaIP.ApplyPath.Results
import GeneralDeltaIP.DisplayIP.Results
import GeneralDeltaIP.CutPrice.Compile
import GeneralDeltaIP.SignedBlock.Results
import GeneralDeltaIP.SignedNear.Results
import GeneralDeltaIP.GuideCopies.Distance

/-! # Strongly polynomial optimization with an original-row signed comparison -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

theorem near_bound {N D k : ℕ} {X : Submodule ℚ (Fin N → ℚ)} {z : Value}
    (h : nearMatrix D k N X z) : d₂ X ≤ k := by
  obtain ⟨_,⟨_,m,A,_,rfl,simple,root⟩,near⟩ := h
  have e := Binary.regularDistance_triangle (Saturation.modTwo X)
    (Saturation.modTwo (space A))
  change d₂ X ≤ _ + d₂ (space A) at e
  rw [signedReduction A simple root,add_zero] at e
  exact e.trans ((Saturation.distance_modTwo_le _ _).trans near)

theorem copiedPrice (D C k g : ℕ) (pos : 0 < D) :
    BasePricingAt (copied (nearMatrix C k)) D g := by
  let F := max C D
  have le : D ≤ F := le_max_right _ _
  have compare := signedNear F g k (pos.trans_le le)
  have base := convertPricing _ _ F g (signedBlock F k) (useNearby _ F F g k le_rfl compare)
  have all := convertPricing _ _ F g (applyPath F k) base
  refine Cut.weaken ?_ all
  rintro N X w cap ⟨n,π,Y,z,surj,space,⟨W,⟨bound,ok⟩,near⟩,eq⟩
  exact ⟨cap.trans le,n,π,Y,z,surj,space,⟨W,⟨bound.trans (le_max_left _ _),ok⟩,near⟩,eq⟩

theorem signedGuide : SignedGuide := by
  intro D C k pos
  obtain ⟨t,bound⟩ := short
  exact displayIP _ D k t pos (bound C k) (fun _ _ _ h ↦ near_bound h) (copiedPrice D C k D pos)

end GroupOptimization.GeneralDeltaIP.Gain.Reading

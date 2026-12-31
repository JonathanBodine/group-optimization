import GeneralDeltaChallenges.PartnersMark
import GeneralDeltaIP.SampleRealize.Results
import GeneralDeltaIP.RolesMoving.Results

/-! # Making both marked positions into roles -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Partners

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles PairDual Signal Mates GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

theorem marked : Marked := by
  intro h k p large
  obtain ⟨G,pair⟩ := Sample.realize large
  let A : Study (Mark h k) h k := ⟨G,Mark.world,pair.mono fun _ h ↦ h.1.1⟩
  obtain ⟨b,hb⟩ := stable G.one (Mark.bit (h := h) (k := k))
  have off := (pair.and (both G hb)).mono fun _ h ↦ h.1.1.2 (h.2.1.trans h.2.2.symm)
  obtain ⟨i,ei⟩ := moving A Mark.i (off.mono fun _ h ↦ h.1)
    (Eventually.of_forall fun x ↦ x.rowOk)
  obtain ⟨c,ec⟩ := moving A Mark.j (off.mono fun _ h ↦ h.2)
    (Eventually.of_forall fun x ↦ ⟨x.colOk.1,x.colOk.2.le⟩)
  exact ⟨A,i,c,b,rfl,ei,ec,hb,pair.mono fun _ h ↦ h.2⟩

end GroupOptimization.GeneralDeltaIP.Partners

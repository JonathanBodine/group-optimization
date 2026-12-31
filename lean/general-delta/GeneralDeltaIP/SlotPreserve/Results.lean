import GeneralDeltaChallenges.PathSlotTable

/-! # Extra coincidences of marks preserve covers -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

private theorem factor {M α β : Type} [Nonempty β] {x : M → α} {y : M → β}
    (h : merges x y) (c : α) : ∃ b, ∀ j, x j = c → y j = b := by
  by_cases ex : ∃ i, x i = c
  · obtain ⟨i,hi⟩ := ex
    exact ⟨y i,fun j hj ↦ h _ _ (hj.trans hi.symm)⟩
  exact ⟨Classical.arbitrary β,fun j hj ↦ (ex ⟨j,hj⟩).elim⟩

theorem preserve : Preserve := by
  rintro M α β inst x y p q ⟨a,b,cov⟩ hp hq
  obtain ⟨u,hu⟩ := factor hp a
  obtain ⟨v,hv⟩ := factor hq b
  exact ⟨u,v,fun j ↦ (cov j).imp (hu j) (hv j)⟩

end GroupOptimization.GeneralDeltaIP.PathSlots

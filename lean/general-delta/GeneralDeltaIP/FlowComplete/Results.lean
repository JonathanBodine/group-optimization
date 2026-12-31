import GeneralDeltaIP.FlowCover.Results
import GeneralDeltaIP.FlowBoard.Results
import GeneralDeltaIP.FlowSearch.Results
import GeneralDeltaIP.FlowJourney.Results
import GeneralDeltaIP.FlowLong.Results
import GeneralDeltaIP.FlowLengths.Results
import GeneralDeltaIP.FlowSeries.Results
import GeneralDeltaIP.FlowAtlas.Results
import GeneralDeltaIP.FlowChain.Results
import GeneralDeltaIP.FlowPiece.Results
import GeneralDeltaIP.FlowSparse.Results
import GeneralDeltaIP.FlowRestrict.Results
import GeneralDeltaIP.FlowGap.Results
import GeneralDeltaIP.FlowFixed.Results
import GeneralDeltaIP.FlowPartition.Results
import GeneralDeltaIP.FlowGlue.Results
import GeneralDeltaIP.FlowRepair.Results
import GeneralDeltaIP.FlowFixed.Marks

/-! # Closing the two recursions for marked table pricing -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

namespace Tables

theorem orderPrice : OrderPrice :=
  Instance.fromBoard Instance.boardPrice Instance.boardSearch Instance.boardSound
    Instance.boardCovers traceBounds Instance.optimalTrace piece sparse restrictPrice chainPrice

theorem fixedPrice (r : ℕ) {G : Type} [AddCommGroup G] {g : ℕ}
    (e : Fin g ≃ G) : FixedPrice r e := by
  suffices ∀ s : ℕ, ∀ (r : ℕ) {G : Type} [AddCommGroup G] {g : ℕ}
      (e : Fin g ≃ G), r + g = s → FixedPrice r e by
    exact @this (r+g) r G _ g e rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro r G _ g e size
    let : Fintype G := Fintype.ofEquiv _ e
    apply fromGap flowGlue markPrice
    apply fromOrder cutPrice cheapRepair atlasPrice orderPrice
    · intro u hu
      exact @ih (u+g) (by omega) u G _ g e rfl
    intro H proper k u
    have smaller : Fintype.card H < Fintype.card G := by
      refine Fintype.card_lt_of_injective_not_surjective (Subtype.val : H → G)
        Subtype.val_injective ?_
      intro onto
      apply proper
      apply top_unique
      intro a _
      obtain ⟨x,hx⟩ := onto a
      exact hx ▸ x.property
    rw [← Fintype.card_congr u,← Fintype.card_congr e,
      Fintype.card_fin,Fintype.card_fin] at smaller
    exact @ih (r+k) (by omega) r H _ k u rfl

end Tables

theorem tablePricing : TablePricing := Tables.fromFixed Tables.fixedPrice

end GroupOptimization.GeneralDeltaIP.Flow

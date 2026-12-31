import GeneralDeltaChallenges.MatesCompress
import GeneralDeltaIP.MatesTransport.Results
import GeneralDeltaIP.MatesLiftValues.Results
import GeneralDeltaIP.SignalEndRules.Results

/-! # The routing determined by the retained labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

theorem liftValues : LiftValues := liftOf conserved

theorem diagonalTest : Diagonal := by
  intro S T _ n P x z
  have h := (endRules P).2.1 x z
  constructor
  · intro eq
    funext i
    rw [← h i,eq i,CharTwo.add_self_eq_zero]
    rfl
  intro zero i
  have e := h i
  rw [show x i = 0 from congrFun zero i] at e
  exact add_right_cancel (e.trans (CharTwo.add_self_eq_zero (ends P x z (i,true))).symm)

theorem correspondence : Correspondence := by
  intro n m M N g al
  obtain ⟨_,_,mono,eq,_⟩ := shores al
  refine ⟨⟨holes N g false,holes N g true,shore g false,shore g true,mono _,mono _⟩,?_⟩
  intro v
  simp only [meets,joined,Mates.diagonal,Function.comp_apply,eq]
  exact ⟨fun h ↦ ⟨fun b ↦ by cases b; exact h.1; exact h.2.1,h.2.2⟩,
    fun h ↦ ⟨h.1 false,h.1 true,h.2⟩⟩

end GroupOptimization.GeneralDeltaIP.Mates

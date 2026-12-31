import GeneralDeltaChallenges.TrackLadder
import GeneralDeltaIP.TrackConflict.Results

/-! # Simultaneous consistency on the cells of two orders -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

theorem align_of_ladders (chooseOrder : Orient) (flip : ReverseAxis)
    (step : Ladder) (exclude : NoLadder) : Align := by
  intro h
  obtain ⟨n,ban⟩ := exclude h
  obtain ⟨k,choose⟩ := chooseOrder n
  refine ⟨8*k,?_⟩
  intro R C S T I P Q _ _ _ _ _ _ _ left right A p D E x y u z good inj dis hD hE
  apply fromBudget x y k
  intro F _ apart
  by_contra! many
  have impossible {L : Type} [LinearOrder L] (w : I → L) (bits : I → ZMod 2)
      (axis : Axis A p E w bits) (v : Fin n → Bool → I) (rev : reversal x w v) : False := by
    obtain ⟨l,q,g,one,two,stairs⟩ := step A p D E x w u bits v inj dis hD axis rev
    exact ban left right A l q g good one two stairs
  obtain ⟨v,first|second⟩ := choose x y F many.le apart
  · exact impossible y z hE v first
  exact impossible _ _ (flip A p E y z hE) v second

end GroupOptimization.GeneralDeltaIP.Track

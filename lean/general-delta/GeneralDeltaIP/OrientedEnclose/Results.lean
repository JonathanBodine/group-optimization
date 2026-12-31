import GeneralDeltaChallenges.OrientedSite
import GeneralDeltaIP.OrientedDirection.Results

/-! # A cut between two local readings is bracketed across samples -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Oriented

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

theorem enclose : Enclose := by
  intro X h k A i u v c b d a e before after inside
  filter_upwards [matchTracks i b,before,after,bothView A.G b inside] with z hs l r h
  intro t
  dsimp only at *
  obtain ⟨⟨one,_,right⟩,⟨two,left',_⟩⟩ := h
  rw [← hs.1] at two left'
  constructor
  · rw [hs.2.1,two]
    exact (l t a).trans left'
  rw [one]
  exact right.trans (r e t)

end GroupOptimization.GeneralDeltaIP.Oriented

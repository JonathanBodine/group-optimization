import GeneralDeltaIP.RoomsPrepare.Basic
import GeneralDeltaIP.RoomsProject.Results
import GeneralDeltaIP.RoomsDouble.Results
import GeneralDeltaIP.RoomsEntry.Results

/-! # The projected cells form a grid with the same indices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rooms

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery

variable {E V I J : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B Z : Set V} {P : ℕ → ℕ → Set V} {W : Drawing a b H h}

theorem project : Project := project_of both

theorem prepare : Prepare := prepare_of project doubled entry

end GroupOptimization.GeneralDeltaIP.Rooms

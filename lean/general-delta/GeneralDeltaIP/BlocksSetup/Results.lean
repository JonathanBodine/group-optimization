import GeneralDeltaIP.BlocksSetup.Basic
import GeneralDeltaIP.BlocksBands.Results
import GeneralDeltaIP.BlocksChain.Results
import GeneralDeltaIP.BlocksTable.Results
import GeneralDeltaIP.BlocksApproaches.Results
import GeneralDeltaIP.FencesPlace.Results
import GeneralDeltaIP.LiftGridRoute.Results

/-! # The spoke alternative and the two wall configurations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Blocks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery Rooms Rectangle LiftGrid

variable {E V : Type} {G : Scene E V} {o : V} {P Q : ℕ → ℕ → Set V}
  {h n m k r i j l w x y u v : ℕ} {L A B X Y S T : Set V}

theorem chain : Chain := chain_of bands

theorem setup : Setup := setup_of tableExists tableLayout chain approaches

theorem dense : Dense := by
  intro N k w
  refine ⟨length (max N k) k w,?_⟩
  intro E V _ _ G o L P ground
  obtain ⟨Q,prepared⟩ := setup ground (le_max_right N k) le_rfl
  exact Fences.place prepared (le_max_left N k)

theorem configurations : Torso.Config := LiftGrid.finish dense

end GroupOptimization.GeneralDeltaIP.Blocks

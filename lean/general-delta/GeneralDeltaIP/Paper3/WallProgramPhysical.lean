import GeneralDeltaIP.Paper3.WallProgramLines
import GeneralDeltaIP.Paper3.PhysicalResults
import GeneralDeltaIP.Paper3.Menger

/-! # The strongly polynomial checkerboard routine -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot


open Diamond Board

theorem physical : Physical := by
  intro Ω E n m z wide k W
  let w := fun i ↦ z i ∘ labels
  let M := Menger.routine
  let u := fun i ↦ Board.iterate M (w i) (m i) (fuel (n i))
  have a : SP E (fun i ↦ plane (u i)) := loopCode M W k
  have ok (i) : Board.complete M (w i) (u i) (m i) := success M (w i) (wide i)
  have pos : ∀ i, 0 < n i := fun i ↦ Nat.lt_of_le_of_lt (Nat.zero_le _) (wide i)
  obtain ⟨H,h⟩ := readLines M W a k pos fun i ↦ (ok i).1
  obtain ⟨V,v⟩ := readLines M (turnTile W) (turnPlane a) k pos fun i ↦ (ok i).2
  exact physicalCode (z := z) h v a

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

import GeneralDeltaIP.BrickMajority.Results
import GeneralDeltaIP.BrickTangle.Results
import GeneralDeltaIP.BrickWidth.Results
import GeneralDeltaIP.BrickBound.Results

/-! # A common tangle on a rectangular array of bricks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Brick

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block

variable {E I J V C : Type} {U : Space E} {X Y S : Set E} {m n k d w : ℕ}
    {p : I → Set E} {b : Fin m × Fin n → Set E}

theorem tangled : Tangled := by
  intro E I C _ _ _ U m n d w p b c shape paths det hm hn pos large
  have orient : Flag.Tangle U w (Small p (limit w (Nat.card C) d)) := by
    apply tangle _ _ _ _ paths.live paths.separate pos large
    intro S ord
    have few := (bound U b c det S).trans (Nat.mul_le_mul_left _ ord)
    exact (majority _ _ _ shape S _ few hm hn).imp
      (fewHits _ _ _ _ _ paths S _) (fewHits _ _ _ _ _ paths Sᶜ _)
  exact ⟨orient,tangleWidth _ _ _ orient⟩

end GroupOptimization.GeneralDeltaIP.Brick

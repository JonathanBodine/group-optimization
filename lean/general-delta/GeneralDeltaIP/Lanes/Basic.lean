import GeneralDeltaChallenges.LaneSelection

/-! # A common labelling for the four possible endpoint orders -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

variable {k : ℕ}

theorem lane_piece (i : Fin (8*k)) :
    lane k i = if i.val < 2*k then i.val/2
      else if i.val < 4*k then (4*k-1-i.val)/2
      else if i.val < 6*k then (i.val-4*k)/2
      else (8*k-1-i.val)/2 := by
  have := i.isLt
  unfold lane
  by_cases h : i.val < 4*k
  · rw [Nat.mod_eq_of_lt h]
    dsimp only
    split_ifs <;> omega
  rw [Nat.mod_eq_sub_mod (by omega : 4*k ≤ i.val),Nat.mod_eq_of_lt (by omega : i.val-4*k < 4*k)]
  dsimp only
  split_ifs <;> omega

theorem lane_rev (i : Fin (8*k)) : lane k i.rev = lane k i := by
  have := i.isLt
  rw [lane_piece,lane_piece,Fin.val_rev]
  split_ifs <;> omega

theorem lane_half (i j : Fin (8*k)) (eq : i.val + 4*k = j.val) : lane k i = lane k j := by
  have := j.isLt
  rw [lane_piece,lane_piece]
  split_ifs <;> omega

theorem lane_pair (i j : Fin (8*k)) (eq : i.val / 2 = j.val / 2) : lane k i = lane k j := by
  have hi := i.isLt
  have hj := j.isLt
  rw [lane_piece,lane_piece]
  split_ifs <;> omega

theorem lane_lt (i : Fin (8*k)) : lane k i < k := by
  have := i.isLt
  rw [lane_piece]
  split_ifs <;> omega

theorem lane_covers (i : Fin k) : ∃ j : Fin (8*k), lane k j = i.val := by
  have := i.isLt
  refine ⟨⟨2*i.val,by omega⟩,?_⟩
  rw [lane_piece]
  simp only
  split_ifs <;> omega

end GroupOptimization.GeneralDeltaIP.Flow

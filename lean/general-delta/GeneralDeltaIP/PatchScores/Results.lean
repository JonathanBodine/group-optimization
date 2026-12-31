import GeneralDeltaChallenges.PatchScores
import GeneralDeltaIP.PatchScores.Depth

/-! # Scores for a padded cover

Choose the truncation radius so that one step of scaled depth meets
both variation bounds. A covering sheet has full depth at its center,
while any positive depth certifies membership.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset

theorem patchScores : PatchScores := by
  intro l δ H hd hh
  obtain ⟨R, large⟩ := exists_nat_gt ((4 + 2*((l : ℝ)+1))*H/δ)
  have pos : 0 < (R : ℝ) := lt_trans (by positivity) large
  let t := H / R
  have step : 0 < t := div_pos hh pos
  have cap : (4 + 2*((l : ℝ)+1))*t < δ := by
    unfold t
    rw [← mul_div_assoc, div_lt_iff₀ pos, mul_comm δ]
    exact (div_lt_iff₀ hd).mp large
  refine ⟨R, ?_⟩
  intro V _ G pad arc blocked adj
  obtain ⟨X, coherent, cover⟩ := PatchScores.index pad
  choose f full inside lip using fun i ↦ PatchScores.depth G R (X i)
  let D : Patch V l := ⟨arc, blocked, X, fun v i ↦ (f i v : ℝ) * t⟩
  refine ⟨D, rfl, rfl, ⟨hd, hh, ?_, ?_, t, step.le, ?_, ?_, ?_⟩, coherent⟩
  · intro v
    obtain ⟨i, sub⟩ := cover v
    refine ⟨i, ?_⟩
    calc
      H = (R : ℝ) * t := (mul_div_cancel₀ _ pos.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (full i v sub)) step.le
  · intro v i h
    refine inside i v (Nat.pos_of_ne_zero fun e ↦ ?_)
    simp [D, e] at h
  · linarith [show 0 < 2*((l : ℝ)+1)*t by positivity]
  · linarith
  intro v w edge i
  have one (x y) (e : G.adj x y) : D.score x i ≤ D.score y i + t := by
    have le : (f i x : ℝ) ≤ (f i y : ℝ) + 1 := by exact_mod_cast lip i x y e
    simpa [D, add_mul] using mul_le_mul_of_nonneg_right le step.le
  have e := adj _ _ edge
  exact abs_le.mpr ⟨by linarith [one w v (G.symm e)], by linarith [one v w e]⟩

end GroupOptimization.GeneralDeltaIP.Gain

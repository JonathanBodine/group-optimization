import GeneralDeltaChallenges.RolesOrder
import GeneralDeltaIP.RolesLines.Results
import GeneralDeltaIP.AlignmentTwins.Results

namespace GroupOptimization.GeneralDeltaIP.Roles

open Timed GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

theorem classifyOf (hit : Hit) : Classify := by
  intro X h k A P obs loc i j
  obtain ⟨lines, cols, rows⟩ := shifted obs
  have span (t : ℤ) : aligned P i (shift j t) ↔ covers (outer P) (shift j) i t := by
    constructor
    · intro eq
      unfold covers
      rw [show (outer P).jump i = (outer P).jump (shift j t) from eq]
      exact ⟨(lines j t _).mpr (.inr (by omega)), (lines j t t).mpr (.inl rfl)⟩
    · intro covered
      exact funext fun c ↦ twins _ loc _ _ (lines j) i t covered c (cols c)
  have left : aligned P i j ↔ (outer P).jump i (shift j (-1)) = 1 ∧
      (outer P).jump i j = 1 := by
    simpa [covers] using span 0
  have right : aligned P i (shift j 1) ↔ (outer P).jump i j = 1 ∧
      (outer P).jump i (shift j 1) = 1 := by
    simpa [covers] using span 1
  rw [(hit obs i _).1, (hit obs i j).1]
  refine ⟨left, ?_⟩
  constructor
  · intro contact
    have rev : Local (reversed (outer P)) := ⟨loc.across, loc.bound, loc.back, loc.test⟩
    have more := second _ rev _ _ (reverseLine _ _ _ (lines j)) i (rows i) 0
      (show (outer P).jump i (shift j 0) = 1 by rwa [shift_zero])
    change (outer P).jump i (shift j (0-1)) = 1 ∨ (outer P).jump i (shift j (0+1)) = 1 at more
    simp only [zero_sub, zero_add] at more
    exact more.imp (fun prev ↦ left.mpr ⟨prev, contact⟩) (fun next ↦ right.mpr ⟨contact, next⟩)
  · exact fun side ↦ side.elim (fun eq ↦ (left.mp eq).2) (fun eq ↦ (right.mp eq).1)

theorem propagate : Propagate := by
  intro X h k A P obs loc i j same
  obtain ⟨lines, cols, rows⟩ := shifted obs
  have eq : (outer P).jump (shift i 0) = (outer P).jump (shift j 0) := by
    rw [shift_zero, shift_zero]
    exact same
  simpa only [aligned, zero_add, zero_sub] using
    neighbors _ loc cols rows _ _ _ _ (lines i) (lines j) 0 0 eq

end GroupOptimization.GeneralDeltaIP.Roles

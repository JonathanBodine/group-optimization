import GeneralDeltaChallenges.RolesSides
import GeneralDeltaIP.RolesOrder.Results

namespace GroupOptimization.GeneralDeltaIP.Roles

open GroupOptimization.GeneralDeltaIP.Alignment GroupOptimization.GeneralDeltaIP.Cross

theorem adjacentOf (so : SideOrder) : Adjacent := by
  intro X h k A P obs loc b i j adj
  obtain ⟨lines, cols, rows⟩ := shifted obs
  have nearShift := (equivalences (A := A)).2.2.2
  have sym {u v : Role A} (h : near u v) := (equivalences (A := A)).2.1.symm h
  have move := (so obs b).2.2.2
  have rev : line (outer P) (fun a ↦ shift i (1-a)) (fun c ↦ shift i (-c)) := by
    intro a c
    rw [lines]
    omega
  have lift (u : Role A) (eq : aligned P (shift i 1) u) : ∃ v, near u v ∧ aligned P i v := by
    have start : (outer P).jump (shift i (1-0)) = (outer P).jump (shift u 0) := by
      rw [sub_zero, shift_zero]
      exact eq
    have next := neighbors _ loc cols rows _ _ _ _ rev (lines u) 0 0 start
    simp only [zero_add, sub_self, shift_zero, zero_sub] at next
    rcases next with left | right
    · exact ⟨_, nearShift u (-1), left⟩
    · exact ⟨_, nearShift u 1, right⟩
  have keep (d : ℤ) (eq : aligned P (shift i 1) (shift j d)) :
      consecutive P b (shift i 1) (shift j d) := by
    refine ⟨eq, (move _ _ _ _ (nearShift i 1) (nearShift j d)).mp adj.2.1, ?_⟩
    intro u alignedU left right
    obtain ⟨v, nearV, same⟩ := lift u alignedU
    exact adj.2.2 v same ((move _ _ _ _ (sym (nearShift i 1)) nearV).mp left)
      ((move _ _ _ _ nearV (sym (nearShift j d))).mp right)
  exact (propagate obs loc i j adj.1).imp (keep (-1)) (keep 1)

end GroupOptimization.GeneralDeltaIP.Roles

import GeneralDeltaIP.WalkUnit.Pulse
import GeneralDeltaIP.WalkDual.Sums

/-! # A positive flow reaches the opposite parity copy -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

/-- If the sink lay outside the reachable set, its cut would have
positive net outflow even though every outgoing arc has zero flow. -/
theorem flowReach : FlowReach := by
  intro V _ f z k flow pos
  let D := (univ : Finset (Node V × Node V)).filter fun e ↦ 0 < f e.1 e.2
  let c (u : Node V) : ℤ := if CanReach D (z,false) u then 1 else 0
  by_contra miss
  have src : c (z,false) = 1 := ite_eq_left (show CanReach D (z,false) (z,false) from .refl)
  have dst : c (z,true) = 0 := ite_eq_right miss
  have cut : ∑ u, ∑ v, (c u - c v) * f u v ≤ 0 := by
    refine sum_nonpos fun u _ ↦ sum_nonpos fun v _ ↦ ?_
    rcases (flow.2.1 u v).eq_or_lt with zero | live
    · rw [← zero, mul_zero]
    apply mul_nonpos_of_nonpos_of_nonneg _ live.le
    have step : CanReach D (z,false) u → CanReach D (z,false) v :=
      fun path ↦ .tail path (mem_filter.mpr ⟨mem_univ _, live⟩)
    by_cases reach : CanReach D (z,false) u
    · simp [c, reach, step reach]
    unfold c
    rw [ite_eq_right reach]
    split <;> omega
  rw [WalkLP.net_sum] at cut
  simp only [flow.2.2, mul_sub, mul_ite, mul_zero, sum_sub_distrib] at cut
  simp [src, dst] at cut
  exact pos.not_ge cut

end GroupOptimization.GeneralDeltaIP.Stable

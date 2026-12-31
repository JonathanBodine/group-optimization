import GeneralDeltaChallenges.DisplayTransfer
import GeneralDeltaIP.ScaledRows.Results

/-! # Full minor bounds for a scaled chart over bounded top minors -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Cap StackedBound

theorem scaledStack : ScaledStack := by
  intro N h q r C a D T K W ht hsub ha scaled hc hw
  obtain ⟨I, hp⟩ := scaled
  obtain ⟨hk, hi⟩ := chart_presents ha hp
  have hs : Presents (stack T W) (rowSpace K) :=
    ⟨hw.full, hw.span.trans (sup_eq_right.mpr hsub)⟩
  have he : q = h + r := hk.dim.symm.trans hs.dim
  subst q
  let J := I ∘ (finSumFinEquiv (m := h) (n := r))
  have hj : ((fromRows T W).submatrix id J).det ≠ 0 := by
    rw [pivot_det]
    exact pivot_ne hs hk hi
  have hcap : rho (Display.space ((fromRows T W).map (Int.castRingHom ℚ))) ≤ C := by
    rw [span_of_stack, hs.2]
    exact hc
  refine ⟨⟨J, hj⟩, fun F ↦ (full_minor_le_of_pivot _ hcap J hj F).trans ?_⟩
  exact Nat.mul_le_mul_left C (pivot_cap ht.bound hp hw.selected finSumFinEquiv)

end GroupOptimization.GeneralDeltaIP.Gain

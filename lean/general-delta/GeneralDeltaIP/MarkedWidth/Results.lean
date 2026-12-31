import GeneralDeltaIP.MarkedWidth.Small
import GeneralDeltaIP.MarkedLattice.Results

/-! # Width forces a large fractional packing of marked circuits -/

namespace GroupOptimization.GeneralDeltaIP.Gain

theorem markedWidth : MarkedWidth := by
  intro r d p b hp hd
  let τ := 1 / (((b : ℝ) + 1) * d.factorial)
  obtain ⟨K,hK,lift⟩ := marked_lift r p hp.pos τ (by
    have := Nat.factorial_pos d
    unfold τ
    positivity)
  refine ⟨K,hK,?_⟩
  intro N h T W s wide a ha
  obtain ⟨x,v,box,ht,hw,mark⟩ := lift T W wide a ha
  exact marked_small s hp hd box ht hw mark

end GroupOptimization.GeneralDeltaIP.Gain

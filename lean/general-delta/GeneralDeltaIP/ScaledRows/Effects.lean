import GeneralDeltaIP.ScaledRows.Bounds
import GeneralDeltaIP.ChangeTop.Results
import GeneralDeltaIP.GainPivot.Results

/-! # Uniform splitting and full gains from a scaled chart -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Cap

/-- Apply splitting in the saturated presentation and transport both
conclusions along the equality of the top row spaces. -/
theorem scaledEffects : ScaledEffects := by
  intro F D C a k d ha hd limit splitting
  obtain ⟨B, pos, split⟩ := splitting
  refine ⟨B, pos, ?_⟩
  intro N h q r T K W full cap fit sub scaled cost small hw
  obtain ⟨U, top, eq, add⟩ := replaceTop full cap hw
  have joint := scaledStack U K W top (eq.le.trans sub) ha scaled cost add
  have bound : C * (D * a^r) ≤ d :=
    (Nat.mul_le_mul_left C (Nat.mul_le_mul_left D (Nat.pow_le_pow_right ha small))).trans limit
  have frame : Frame U W d :=
    ⟨⟨top.pivot, fun I ↦ (top.bound I).trans hd⟩,
     ⟨joint.pivot, fun I ↦ (joint.bound I).trans bound⟩⟩
  obtain ⟨J, pivot⟩ := joint.pivot
  apply topEffects eq _ (fullGains_of_pivot U W J d pivot (frame.joint.bound J))
  apply split U W small frame
  rwa [Fits, eq]

end GroupOptimization.GeneralDeltaIP.Gain

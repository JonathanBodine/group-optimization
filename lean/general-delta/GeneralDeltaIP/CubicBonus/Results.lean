import GeneralDeltaIP.CubicBonus.Extension
import GeneralDeltaIP.CubicBonus.Formula
import GeneralDeltaIP.CubicBonus.Code

/-! # Bonus representation of the penalized three-bit score -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

theorem cubicBonus : CubicBonus := by
  intro D w H ne nn sm
  have total := Cubic.extend_super ne nn sm
  exact ⟨total, Cubic.extend_bound ne nn, Cubic.nonneg _ total, Cubic.formula _⟩

theorem cubicBonusCode : CubicBonusCode := by
  intro Ω E D w H bits data penalty
  exact Cubic.coeff_code (Cubic.extend_code bits data penalty)

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted

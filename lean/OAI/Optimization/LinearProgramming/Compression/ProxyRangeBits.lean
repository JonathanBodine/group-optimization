import OAI.Optimization.LinearProgramming.Compression.ProxyCost

/-! The rational powers that actually occur in the bounded range search have small encodings,
including the first upper bound and the rejected trials in the downward binary search. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression

open OAI.Optimization.LinearProgramming.RAM

theorem exponent_le_ratBits {mag : ℚ} (hm : 0 < mag) {e : ℕ}
    (h : (2 : ℚ)^e ≤ normalizedMagnitude mag) : e ≤ ratBits mag := by
  have hu : (2 : ℝ)^e ≤ (normalizedMagnitude mag : ℝ) := by exact_mod_cast h
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hu
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, logb_normalizedMagnitude hm] at hl
  have h' := hl.trans (abs_logb_le_rat_bits hm)
  have hn : e ≤ mag.num.natAbs.size + mag.den.size := by exact_mod_cast h'
  exact hn.trans (magnitude_size_le_ratBits mag)

end Compression
end LinearProgramming
end Optimization
end OAI

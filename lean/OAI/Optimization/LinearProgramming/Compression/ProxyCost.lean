import OAI.Optimization.LinearProgramming.Compression.ProxyBounds
import OAI.Optimization.LinearProgramming.Compression.PowerBits

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression

open OAI.Optimization.LinearProgramming.RAM
open scoped BigOperators

private theorem size_le_log2_succ (n : ℕ) : n.size ≤ n.log2+1 := by
  cases Nat.eq_zero_or_pos n with
  | inl h => simp [h]
  | inr h => exact Nat.size_le.mpr ((Nat.log2_lt h.ne').mp (Nat.lt_succ_self _))

theorem magnitude_size_le_ratBits (q : ℚ) : q.num.natAbs.size + q.den.size ≤ ratBits q := by
  have h₁ := size_le_log2_succ q.num.natAbs
  have h₂ := size_le_log2_succ q.den
  unfold ratBits
  omega

theorem proxyThreshold_le_ratBits {fuel k : ℕ} {q : ℚ} (hq : 0 < q)
    (hsym : logProxyNumerator fuel k q = none) : 2 ^ fuel ≤ ratBits q :=
  (threshold_le_rat_bits_of_symbolic hq hsym).trans (magnitude_size_le_ratBits q)

end Compression
end LinearProgramming
end Optimization
end OAI

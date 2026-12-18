import OAI.Optimization.LinearProgramming.Compression.RequestSize

/-! Coefficient sizes of every affine sign oracle call of an accepted request. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression

open scoped BigOperators

/-- For grid denominator `2^p` all these queries have one-norm at most this power of
two. Thus their bit lengths are polynomial even if the input logarithms are very large. -/
theorem requestGridArgs_bit_cap (d p : ℕ) :
    4 * 2^p * (requestCutoff d)^2 ≤ 2^(p+4*d+12) := by
  have hd : d+3 ≤ 2^(d+3) := by exact Nat.le_of_lt (Nat.lt_two_pow_self (n := d+3))
  have hk : requestCutoff d ≤ 2^(d+2) * 2^(d+3) := Nat.mul_le_mul_left _ hd
  rw [← pow_add] at hk
  calc
    4 * 2^p * (requestCutoff d)^2 ≤ 4 * 2^p * (2^(d+2+(d+3)))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 2)
    _ = 2^(p+4*d+12) := by
      rw [← pow_mul, show 4 = (2 : ℕ)^2 by decide, ← pow_add, ← pow_add]
      congr 1
      omega

end Compression
end LinearProgramming
end Optimization
end OAI

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-! Explicit common bounds for the short rational point and its affine evaluations in
Section 3. In particular, the exponent of the final power of two depends only on the
matrix dimension. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression

/-- Numerator and denominator bound for a Cramer point. -/
def offlinePointCap (s K : ℕ) : ℕ := s.factorial * (K ^ (s + 2)) ^ s

/-- Bound for an affine evaluation of a point of bounded height. -/
def offlineValueCap (s C Y : ℕ) : ℕ := (s + 1) * ((C + 1) * (Y + 1)) ^ (s + 2)

theorem offlinePointCap_mono {s t K : ℕ} (hst : s ≤ t) (hK : 0 < K) :
    offlinePointCap s K ≤ offlinePointCap t K := by
  unfold offlinePointCap
  apply Nat.mul_le_mul (Nat.factorial_le hst)
  calc
    _ ≤ (K ^ (t + 2)) ^ s :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_right hK (Nat.add_le_add_right hst 2)) s
    _ ≤ _ := Nat.pow_le_pow_right (Nat.pow_pos hK) hst

theorem offlinePointCap_le_two_pow (s : ℕ) {K k : ℕ} (hK : K ≤ 2 ^ k) :
    offlinePointCap s K ≤ 2 ^ (s * s + k * (s + 2) * s) := by
  have hf : s.factorial ≤ (2 ^ s) ^ s :=
    (Nat.factorial_le_pow s).trans (Nat.pow_le_pow_left s.lt_two_pow_self.le s)
  unfold offlinePointCap
  calc
    _ ≤ (2 ^ s) ^ s * ((2 ^ k) ^ (s + 2)) ^ s :=
      Nat.mul_le_mul hf (Nat.pow_le_pow_left (Nat.pow_le_pow_left hK _) _)
    _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, Nat.mul_assoc k]

end Compression
end LinearProgramming
end Optimization
end OAI

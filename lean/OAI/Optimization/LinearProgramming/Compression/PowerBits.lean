import GroupOptimization.LP.Basic
import OAI.Optimization.LinearProgramming.Compression.Proxy
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Size
import Mathlib.Tactic

/-! Sizes of the rational products used to evaluate an affine form in minor logarithms. -/

open scoped BigOperators

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression

open OAI.Optimization.LinearProgramming.RAM

private theorem log2_le_of_le_mul {z x y : ℕ} (h : z ≤ x * y) :
    z.log2 ≤ x.log2 + y.log2 + 1 := by
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · simp
  apply Nat.le_of_lt_succ
  apply (Nat.log2_lt hz.ne').2
  calc
    z ≤ x * y := h
    _ < 2^(x.log2 + 1) * 2^(y.log2 + 1) :=
      (Nat.mul_le_mul_right y (Nat.lt_log2_self (n := x)).le).trans_lt
        (Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n := y)) (by positivity))
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- Reduced numerator and denominator separately divide the unreduced product.
The encoding length of a product is at most the sum of its input lengths. -/
theorem ratBits_mul_le_add (q r : ℚ) : ratBits (q * r) ≤ ratBits q + ratBits r := by
  have hn : (q*r).num.natAbs ≤ q.num.natAbs * r.num.natAbs := by
    rw [Rat.mul_num, ← Int.natAbs_mul]
    apply Int.natAbs_ediv_le_natAbs
  have hd : (q*r).den ≤ q.den * r.den :=
    Nat.le_of_dvd (Nat.mul_pos q.pos r.pos) (Rat.mul_den_dvd q r)
  have hn' := log2_le_of_le_mul hn
  have hd' := log2_le_of_le_mul hd
  unfold ratBits
  omega

@[simp] theorem ratBits_inv_eq (q : ℚ) : ratBits q⁻¹ = ratBits q := by
  by_cases h : q.num = 0
  · rw [Rat.zero_of_num_zero h, inv_zero]
  · simp [ratBits, Rat.den_inv, h, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero h,
      Nat.add_comm, Nat.add_left_comm]

@[simp] theorem ratBits_one_value : ratBits 1 = 3 := rfl

theorem ratBits_natPow_le (q : ℚ) (n : ℕ) : ratBits (q^n) ≤ 3 + n * ratBits q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, ← Nat.add_assoc]
    exact (ratBits_mul_le_add _ _).trans (Nat.add_le_add_right ih _)

theorem ratBits_intPow_le (q : ℚ) (z : ℤ) : ratBits (q^z) ≤ 3 + z.natAbs * ratBits q := by
  cases z with
  | ofNat n => simpa using ratBits_natPow_le q n
  | negSucc n => simpa [zpow_negSucc] using ratBits_natPow_le q (n+1)

/-- The exponent encoded by least-significant-bit-first input. -/
def exponentDigits : List Bool → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (exponentDigits bs)

@[simp] theorem exponentDigits_bits (n : ℕ) : exponentDigits n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih => rw [Nat.bits_append_bit n b h, exponentDigits, ih]

end Compression
end LinearProgramming
end Optimization
end OAI

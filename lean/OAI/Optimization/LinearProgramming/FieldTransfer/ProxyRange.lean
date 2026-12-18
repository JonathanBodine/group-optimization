import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bounded range reduction by repeated squaring and greedy binary descent in §3.4. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace FieldTransfer
namespace RealProxy

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A small result records the integer exponent and its actual field power.
The counter includes both the upward and the downward comparisons. -/
structure PowerSearchResult (K : Type*) where
  answer : Option (ℕ × K)
  comparisons : ℕ

/-- First square until finding a strict upper bound or reaching the threshold.
On the return path, use the powers already constructed to recover all exponent bits. -/
def powerSearch : ℕ → K → K → PowerSearchResult K
  | 0, z, p =>
      if z < p then ⟨some (0, 1), 1⟩ else ⟨none, 1⟩
  | fuel + 1, z, p =>
      if z < p then ⟨some (0, 1), 1⟩ else
        let ret := powerSearch fuel z (p * p)
        match ret.answer with
        | none => ⟨none, ret.comparisons + 1⟩
        | some (e, q) =>
          let next := q * p
          if z < next then ⟨some (2 * e, q), ret.comparisons + 2⟩
          else ⟨some (2 * e + 1, next), ret.comparisons + 2⟩

/-- A small answer is an exact exponent bracket. Saturation means the largest prescribed
power was actually reached. No comparison against that potentially enormous power is
performed on the branch that stops early. -/
theorem powerSearch_spec (fuel : ℕ) (z p : K) (hz : 1 ≤ z) (hp : 1 < p) :
    (powerSearch fuel z p).comparisons ≤ 2 * fuel + 1 ∧
    (match (powerSearch fuel z p).answer with
     | none => p ^ (2 ^ fuel) ≤ z
     | some (e, q) => q = p ^ e ∧ q ≤ z ∧ z < q * p ∧ e < 2 ^ fuel) := by
  induction fuel generalizing p with
  | zero =>
    by_cases h : z < p
    · simpa [powerSearch, h] using (show 1 ≤ z ∧ z < p from ⟨hz, h⟩)
    · simp [powerSearch, h, le_of_not_gt h]
  | succ n ih =>
    by_cases h : z < p
    · simp [powerSearch, h, hz]
    · have hsq : 1 < p * p := by nlinarith [sq_nonneg (p-1)]
      have hrec := ih (p * p) hsq
      have hpow (k : ℕ) : (p * p) ^ k = p ^ (2 * k) := by
        rw [← sq, pow_mul]
      cases hr : powerSearch n z (p * p) with
      | mk answer cost =>
        rw [hr] at hrec
        obtain ⟨hc, ho⟩ := hrec
        change cost ≤ 2 * n + 1 at hc
        cases answer with
        | none =>
          change (p * p) ^ (2 ^ n) ≤ z at ho
          rw [hpow, ← Nat.pow_succ'] at ho
          simpa [powerSearch, h, hr, ho] using (show cost + 1 ≤ 2 * (n + 1) + 1 by omega)
        | some pair =>
          rcases pair with ⟨e, q⟩
          change q = (p*p)^e ∧ q ≤ z ∧ z < q*(p*p) ∧ e < 2^n at ho
          obtain ⟨hq, hqz, hzq, he⟩ := ho
          rw [hpow] at hq
          have hcost : cost + 2 ≤ 2 * (n+1) + 1 := by omega
          by_cases ht : z < q * p
          · have he' : 2 * e < 2 ^ (n+1) := by rw [Nat.pow_succ']; omega
            simp only [powerSearch, ite_eq_right h, hr, ite_eq_left ht]
            exact ⟨hcost, hq, hqz, ht, he'⟩
          · have hn : q * p ≤ z := le_of_not_gt ht
            have hzq' : z < q * p * p := by simpa [mul_assoc] using hzq
            have hq' : q * p = p ^ (2 * e + 1) := by rw [hq, pow_succ]
            have he' : 2 * e + 1 < 2 ^ (n+1) := by rw [Nat.pow_succ']; omega
            simp only [powerSearch, ite_eq_right h, hr, ite_eq_right ht]
            exact ⟨hcost, hq', hn, hzq', he'⟩

/-- The single reciprocal normalizes a positive magnitude to the interval `[1,∞)`. -/
def normalizedMagnitude (mag : K) : K := if mag < 1 then mag⁻¹ else mag

theorem one_le_normalizedMagnitude {mag : K} (h : 0 < mag) : 1 ≤ normalizedMagnitude mag := by
  by_cases hm : mag < 1
  · simpa [normalizedMagnitude, hm] using (one_le_inv₀ h).mpr hm.le
  · simpa [normalizedMagnitude, hm] using le_of_not_gt hm

end RealProxy
end FieldTransfer
end LinearProgramming
end Optimization
end OAI

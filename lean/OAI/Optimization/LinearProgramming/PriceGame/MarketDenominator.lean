import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring

/-! Clearing denominators of the expert weights in the balanced-price market. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Market
namespace Denominator

open scoped BigOperators

variable {E : Type*} [Fintype E]

/-- When the positive rational weight has denominator dividing `Q`, this is its integral
supply in units of `1 / Q`. -/
def qty (Q : ℕ) (weight : ℚ) : ℕ := weight.num.natAbs * (Q / weight.den)

theorem cast_qty {Q : ℕ} {weight : ℚ} (hw : 0 ≤ weight) (hd : weight.den ∣ Q) :
    (qty Q weight : ℚ) = Q * weight := by
  have hnum : (weight.num.natAbs : ℚ) = (weight.num : ℚ) := by
    calc
      (weight.num.natAbs : ℚ) = ((weight.num.natAbs : ℤ) : ℚ) := (Int.cast_natCast _).symm
      _ = (weight.num : ℚ) := congrArg (fun z : ℤ => (z : ℚ))
        (Int.eq_natAbs_of_nonneg (Rat.num_nonneg.mpr hw)).symm
  have hn : (weight.num : ℚ) = weight * (weight.den : ℚ) :=
    (div_eq_iff (by exact_mod_cast weight.den_ne_zero)).mp weight.num_div_den
  have hfactor : ((Q / weight.den : ℕ) : ℚ) * weight.den = Q := by
    exact_mod_cast Nat.div_mul_cancel hd
  rw [qty, Nat.cast_mul, hnum, hn, ← hfactor]
  ring

theorem size_mul_le_add (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact (Nat.mul_le_mul_right b (Nat.lt_size_self a).le).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self b) (Nat.two_pow_pos _))

end Denominator
end Market
end PriceGame
end LinearProgramming
end Optimization
end OAI

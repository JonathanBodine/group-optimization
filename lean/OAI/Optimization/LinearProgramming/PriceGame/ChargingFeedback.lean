import OAI.Optimization.LinearProgramming.PriceGame.StatesOracle
import OAI.Optimization.LinearProgramming.PriceGame.ChargingTrial

/-! # Feedback from a successful child at a trial probe

The inherited state controls every nonnegative surplus. A strictly positive pivot
controls every surplus at least as large as its own. Inputs to the query at a tie
are the mapped prices and the designated coordinate. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Charging

open States

/-- Signed baseline shortfall before changing the shift. -/
def probeSurplus {I : Type*} (P y : I → ℚ) (h : Bool) (t : ℚ) (i : I) : ℚ :=
  P i - t - signed h (y i)

/-- The new shift depends on the selected pivot and the actual probe prices. -/
def pivotShift {I : Type*} (P y : I → ℚ) (h : Bool) (i : I) : ℚ := P i - signed h (y i)

/-- Trial misses use the price threshold expressed in the price's original sign. -/
theorem misses_iff_positive_surplus {I : Type*} (P y : I → ℚ) (h : Bool) (t : ℚ) (i : I) :
    misses h (signed h (P i - t)) (y i) = true ↔ 0 < probeSurplus P y h t i := by
  cases h <;> simp [misses, probeSurplus, signed]
  constructor <;> intro hlt <;> linarith

/-- An active child state's description in the charging proof, with public
baseline `y`. There are no extra obligations on inactive parent coordinates. -/
def childPass {I : Type*} (S : I → Prop) (P y : I → ℚ) (h : Bool)
    (shift : ℚ) (x : I × Bool → ℚ) : Prop :=
  Succeeds (childActive S P y h shift) (fun q => P q.1) x h shift

/-- The inherited success condition in the Boolean form used by the final-call
median count, with the threshold sign reversed at a negative hidden sign. -/
theorem inherited_mapped_prices_do_not_miss {I : Type*} {S : I → Prop} {P y : I → ℚ}
    {h : Bool} {t : ℚ} {x : I × Bool → ℚ} (win : childPass S P y h t x)
    {i : I} (hi : S i) : misses h (signed h (P i - t)) (parentPrices y x i) = false := by
  have hm := succeeds_parent win i hi
  cases h <;> simp [misses, signed] at hm ⊢ <;> linarith

end Charging
end PriceGame
end LinearProgramming
end Optimization
end OAI

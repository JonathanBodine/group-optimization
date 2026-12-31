import GeneralDeltaChallenges.Cutting
import Mathlib.Tactic.Linarith

/-! # An integral objective for the separation call -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N h r : ℕ} {G : Type} (p : Price r)
  (P : Fiber N h r G) (c : Fin N → ℤ)

theorem Price.value (x : Fin N → ℤ) :
    p.objective P.W c ⬝ᵥ x = p.den * (c ⬝ᵥ x) - p.num ⬝ᵥ (P.W *ᵥ x) := by
  rw [objective, sub_dotProduct, smul_dotProduct, smul_eq_mul, mulVec_transpose,
    dotProduct_mulVec]

theorem Price.cut_iff (V : ℤ) (x : Fin N → ℤ) :
    P.Cut c V x p.val ↔ p.den * V - p.num ⬝ᵥ P.t ≤ p.objective P.W c ⬝ᵥ x := by
  have hd : (0 : ℚ) < p.den := by exact_mod_cast p.pos
  have he : (p.den : ℚ) * (∑ j, p.val j * (((P.W *ᵥ x) j : ℚ) - (P.t j : ℚ))) =
      ((p.num ⬝ᵥ (P.W *ᵥ x) : ℤ) : ℚ) - ((p.num ⬝ᵥ P.t : ℤ) : ℚ) := by
    unfold dotProduct
    rw [Finset.mul_sum, Int.cast_sum, Int.cast_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Price.val,← mul_assoc,mul_div_cancel₀ _ hd.ne',mul_sub,Int.cast_mul,Int.cast_mul]
  rw [Fiber.Cut,← mul_le_mul_iff_right₀ hd,mul_add,he,value]
  have h : ((p.den * V - p.num ⬝ᵥ P.t : ℤ) : ℚ) ≤
      ((p.den * (c ⬝ᵥ x) - p.num ⬝ᵥ (P.W *ᵥ x) : ℤ) : ℚ) ↔
      p.den * V - p.num ⬝ᵥ P.t ≤ p.den * (c ⬝ᵥ x) - p.num ⬝ᵥ (P.W *ᵥ x) := by
    exact_mod_cast Iff.rfl
  rw [← h]
  push_cast
  constructor <;> intro <;> linarith

/-- For a fixed gain the adjusted cost orders words by their original cost. -/
theorem Price.same_gain {x y : Fin N → ℤ} (he : P.W *ᵥ x = P.W *ᵥ y) :
    p.objective P.W c ⬝ᵥ x ≤ p.objective P.W c ⬝ᵥ y ↔ c ⬝ᵥ x ≤ c ⬝ᵥ y := by
  rw [value,value,he,sub_le_sub_iff_right,mul_le_mul_iff_right₀ p.pos]

end GroupOptimization.GeneralDeltaIP.Gain

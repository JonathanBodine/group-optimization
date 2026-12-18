import OAI.Optimization.LinearProgramming.PriceGame.MomentRational

/-! Replaying a prefix of an adaptive trial gives the weights available when the
next query was chosen. The statements cover both the probe phase and the final
phase, where the local updates have already stopped. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame

namespace Moment

open Finset

theorem localWeightQ_congr_prefix {E : Type*} (η : ℚ) (w : E → ℚ)
    {g g' : ℕ → E → ℚ} (t : ℕ) (e : E) (h : ∀ i < t, g i e = g' i e) :
    localWeightQ η w g t e = localWeightQ η w g' t e := by
  unfold localWeightQ
  congr 1
  exact prod_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem deepWeightQ_congr_prefix {E : Type*} (w : E → ℚ)
    {s s' : ℕ → E → ℕ} (t : ℕ) (e : E) (h : ∀ i < t, s i e = s' i e) :
    deepWeightQ w s t e = deepWeightQ w s' t e := by
  unfold deepWeightQ
  rw [sum_congr rfl fun i hi => h i (mem_range.mp hi)]

@[simp] theorem localWeightQ_zero {E : Type*} (η : ℚ) (w : E → ℚ)
    (g : ℕ → E → ℚ) (e : E) : localWeightQ η w g 0 e = w e := by
  simp [localWeightQ]

theorem localWeightQ_succ {E : Type*} (η : ℚ) (w : E → ℚ)
    (g : ℕ → E → ℚ) (t : ℕ) (e : E) :
    localWeightQ η w g (t + 1) e = localWeightQ η w g t e * (1 + η * g t e) := by
  simp [localWeightQ, prod_range_succ, mul_assoc]

end Moment

namespace TrialExecution

open Moment

/-- Restrict a table of answers to the first (j) entries. -/
def takePrefix {n : ℕ} {A : Type*} (xs : Fin n → A) (j : ℕ) (hj : j ≤ n) :
    Fin j → A := fun i => xs ⟨i, lt_of_lt_of_le i.isLt hj⟩

end TrialExecution

end PriceGame
end LinearProgramming
end Optimization
end OAI

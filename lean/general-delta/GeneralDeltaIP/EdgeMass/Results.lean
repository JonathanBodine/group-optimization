import GeneralDeltaChallenges.Bias
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Charging both endpoints of an oriented edge

An independent set collects exactly one endpoint charge from every
edge it meets. Each missed edge therefore contributes twice its load
to the deficit.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {V : Type} [Fintype V]

theorem chargeSum (μ : V → V → ℚ) (b : V → ℚ) :
    ∑ x, mass μ x * b x = ∑ x, ∑ y, μ x y * (b x + b y) := by
  simp only [mass, sum_mul, add_mul, mul_add, sum_add_distrib]
  exact congrArg (_ + ·) (sum_comm)

theorem bitSum (w : V → ℚ) (A : Finset V) :
    ∑ x, w x * bit A x = total w A := by
  simp [bit, mul_ite, total]

theorem Loads.deficit {μ : V → V → ℚ} {G : Graph V} {A S : Finset V}
    (h : Loads G A μ) (hs : Independent G S) :
    total (mass μ) A - 2 * total (mass μ) S = 2 * missed μ S := by
  rw [← bitSum, ← bitSum, chargeSum, chargeSum, missed, toll]
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  by_cases zero : μ x y = 0
  · simp [zero]
  obtain ⟨hx,hy,e⟩ := h.supported x y zero
  by_cases xs : x ∈ S
  · have ys : y ∉ S := fun hy' ↦ hs xs hy' e
    simp [bit, hx, hy, xs, ys, one_add_one_eq_two, mul_comm]
  by_cases ys : y ∈ S <;> simp [bit, hx, hy, xs, ys, one_add_one_eq_two, mul_comm]

end GroupOptimization.GeneralDeltaIP.Stable

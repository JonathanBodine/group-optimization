import GeneralDeltaIP.StableCore.Basic

/-! # The fractional part of the optimum

Replacing the fractional coordinates by halves preserves every
positively priced edge sum. The resulting objective is unchanged.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable.Relax

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A : Finset V} {w : V → ℤ}
  {x : V → ℚ} {μ : V → V → ℚ}

theorem bit_profit (w : V → ℤ) (S : Finset V) :
    profit w (bit S) = ((∑ i ∈ S, w i : ℤ) : ℚ) := by
  simpa [profit,total] using bitSum (fun i ↦ (w i : ℚ)) S

theorem Prices.core_value (p : Prices G A w x μ) (h : Feasible G A x) :
    profit w x = ((∑ i ∈ ones x, w i : ℤ) : ℚ) + ((∑ i ∈ core x, w i : ℤ) : ℚ) / 2 := by
  let b := fun i ↦ x i - (bit (ones x) i + bit (core x) i / 2)
  have vanish (i) (hi : i ∉ core x) : b i = 0 := by
    rcases h.out_core hi with hz | hz <;> simp [b, bit, hz]
  have inner (i) (hi : i ∈ core x) : b i = x i - 1/2 := by
    have hn := disjoint_right.mp (disjoint_ones_core x) hi
    simp only [b, bit, ite_eq_right hn, ite_eq_left hi, zero_add]
  have zero : profit w b = 0 := by
    calc
      _ = ∑ i, mass μ i * b i := by
        refine sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ core x
        · rw [p.fractional i (mem_core.mp hi).1 (mem_core.mp hi).2]
        simp [vanish i hi]
      _ = 0 := by
        rw [chargeSum]
        refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_
        by_cases e : μ i j = 0
        · rw [e,zero_mul]
        apply mul_eq_zero_of_right
        by_cases hi : i ∈ core x
        · rw [inner i hi, inner j (p.mate_core hi (.inl e))]
          linarith [p.tight i j (lt_of_le_of_ne (p.loads.nonneg i j) (Ne.symm e))]
        have hj : j ∉ core x := fun hj ↦ hi (p.mate_core hj (.inr e))
        rw [vanish i hi,vanish j hj,zero_add]
  rw [← bit_profit, ← bit_profit, ← sub_eq_zero]
  simpa only [profit, b, mul_sub, mul_add, ← mul_div_assoc, sum_sub_distrib, sum_add_distrib,
    ← sum_div] using zero

end GroupOptimization.GeneralDeltaIP.Stable.Relax

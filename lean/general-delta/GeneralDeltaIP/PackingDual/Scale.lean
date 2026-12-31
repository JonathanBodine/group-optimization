import GeneralDeltaChallenges.PositivePacking

/-! # Arbitrary capacity in the fractional packing inequality -/

namespace GroupOptimization.GeneralDeltaIP.Gain.PackingDual

open Finset

/-- A bound for unit capacities scales to any nonnegative capacity.
If the inequality fails, the capacity can first be increased strictly
while preserving the violation, even if it was zero. -/
theorem scale {N b : ℕ} {P : (Fin N → ℤ) → Prop} (bound : Packed P b)
    {ι : Type} [Fintype ι] (f : ι → Fin N → ℤ) (hf : ∀ j, P (f j))
    (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) (t : ℝ) (ht : 0 ≤ t)
    (load : ∀ i, ∑ j, w j * (f j i : ℝ) ≤ t) :
    ∑ j, w j ≤ (b : ℝ) * t := by
  by_contra! violation
  let u := ((∑ j, w j) + t) / ((b : ℝ) + 1)
  have pos : 0 < (b : ℝ) + 1 := by positivity
  have htu : t < u := by
    apply (lt_div_iff₀ pos).mpr
    linarith
  have hu : 0 < u := ht.trans_lt htu
  have unit (i : Fin N) : ∑ j, w j / u * (f j i : ℝ) ≤ 1 := by
    simp only [div_mul_eq_mul_div, ← sum_div]
    exact (div_le_one hu).mpr ((load i).trans htu.le)
  have sum := bound f (fun j ↦ w j / u) hf (fun j ↦ div_nonneg (hw j) hu.le) unit
  rw [← sum_div, div_le_iff₀ hu] at sum
  have eq : u * ((b : ℝ) + 1) = (∑ j, w j) + t := div_mul_cancel₀ _ pos.ne'
  linarith

end GroupOptimization.GeneralDeltaIP.Gain.PackingDual

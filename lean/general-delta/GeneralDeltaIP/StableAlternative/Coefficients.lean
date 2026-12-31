import GeneralDeltaChallenges.StableAlternative
import GeneralDeltaIP.Flips.Results
import GeneralDeltaIP.StableValue.Basic

/-! # An integral comparison gives a strict fractional price gap -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V]

private theorem extend_sum (S : Finset V) (v : V → ℤ) :
    ∑ i ∈ S, v i = ∑ i, if i ∈ S then v i else 0 := by
  rw [← sum_filter]
  simp

/-- The coefficient vector gives three copies of the old set plus
the signed increment on the closed set. -/
theorem coeff_sum (G : Graph V) (A Y U : Finset V) (v : V → ℤ) :
    ∑ i, coeff Y U i * v i = 3 * (∑ i ∈ Y, v i) + (market G A v Y).gain U := by
  rw [Market.gain, extend_sum Y, extend_sum U, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hu : i ∈ U <;> by_cases hy : i ∈ Y <;>
    simp [coeff, market, signed, hu, hy]
  ring

theorem priceGap : PriceGap := by
  intro V _ _ G A Y U v sub ind cl better
  obtain ⟨feasible, eq⟩ := halfway G A v Y U sub ind cl
  obtain ⟨S, ss, si, optimum⟩ := attained G A v
  refine ⟨mid Y U, feasible, ?_⟩
  have strict := better S ss si
  rw [optimum, coeff_sum G A] at strict
  have cast : (3 : ℚ) * (alpha G A v : ℚ) <
      3 * ((∑ i ∈ Y, v i : ℤ) : ℚ) + ((market G A v Y).gain U : ℚ) := by
    exact_mod_cast strict
  linarith

end GroupOptimization.GeneralDeltaIP.Stable

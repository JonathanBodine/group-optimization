import GeneralDeltaChallenges.PerturbWeights
import GroupOptimization.GroupConstrainedIP.OrderedEquations

/-! # The width-one case of Paper II's digit perturbation -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix GroupConstrainedIP GroupConstrainedIP.Stages
open GroupConstrainedIP.orderedEquations_aux_search (Width uniqueCost)

variable {n : ℕ}

private def digit (S : Finset (Fin n)) (i : Fin n) : ℤ := if i ∈ S then 1 else 0

private theorem binary_width : Width (Set.range (digit (n := n))) 1 := by
  rintro _ ⟨S,rfl⟩ _ ⟨T,rfl⟩ j
  unfold digit
  split <;> split <;> decide

private theorem digit_sum (w : Fin n → ℤ) (S : Finset (Fin n)) :
    rowMap w (digit S) = ∑ i ∈ S, w i := by
  simp [evaluate_int, dotProduct, digit, mul_ite]

private theorem tilted_sum (w : Fin n → ℤ) (S : Finset (Fin n)) :
    rowMap (uniqueCost 1 w) (digit S) = ∑ i ∈ S, tilt w i := by
  rw [digit_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp [uniqueCost, orderedEquations_aux_search.tilt, orderedEquations_aux_search.digits, tilt]

theorem perturbWeights : PerturbWeights := by
  intro n w S T
  have hs := Set.mem_range_self (f := digit) S
  have ht := Set.mem_range_self (f := digit) T
  rw [← tilted_sum, ← tilted_sum, ← digit_sum, ← digit_sum]
  refine ⟨fun eq ↦ ?_,binary_width.strict hs ht⟩
  have same := binary_width.injective w hs ht eq
  ext i
  have hi := congrFun same i
  by_cases h : i ∈ S <;> by_cases k : i ∈ T <;> simp_all [digit]

end GroupOptimization.GeneralDeltaIP.Stable

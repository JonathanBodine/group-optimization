import GeneralDeltaChallenges.PiercingPrices

/-! # A neighborhood of bounded weight by charging intersecting pairs -/

namespace GroupOptimization.GeneralDeltaIP.Piercing

open Finset
open scoped Classical

theorem light : Light := by
  intro I P A L k meets few D w t nonempty nn pos bound
  let charge (i j) := w i * ∑ p ∈ L i, if p ∈ A j then w j else 0
  have nonneg (j : I) (p : P) : 0 ≤ if p ∈ A j then w j else 0 := by
    split
    · exact nn j
    exact le_rfl
  have positive (i j) : 0 ≤ charge i j :=
    mul_nonneg (nn i) (sum_nonneg fun p _ ↦ nonneg j p)
  have pay (i j) (hit : ∃ p ∈ L i, p ∈ A j) : w i * w j ≤ charge i j := by
    obtain ⟨p, hp, hj⟩ := hit
    apply mul_le_mul_of_nonneg_left _ (nn i)
    exact (ite_eq_left hj).symm.le.trans (single_le_sum (fun q _ ↦ nonneg j q) hp)
  have pair (i j) (hit : (A i ∩ A j).Nonempty) :
      w i * w j ≤ charge i j + charge j i := by
    rcases meets i j hit with left | right
    · exact (pay i j left).trans (le_add_of_nonneg_right (positive j i))
    rw [mul_comm]
    exact (pay j i right).trans (le_add_of_nonneg_left (positive i j))
  have localBound (i) : w i * (∑ j ∈ neighborhood A D i, w j) ≤
      ∑ j ∈ D, (charge i j + charge j i) := by
    rw [mul_sum]
    refine (sum_le_sum fun j hj ↦ pair i j (mem_filter.mp hj).2).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun j _ _ ↦ add_nonneg (positive i j) (positive j i))
  have row (i) : (∑ j ∈ D, charge i j) ≤ w i * (k * t) := by
    unfold charge
    rw [← mul_sum, sum_comm]
    apply mul_le_mul_of_nonneg_left _ (nn i)
    calc
      _ ≤ ∑ _ ∈ L i, t := sum_le_sum fun p _ ↦ bound p
      _ = ((L i).card : ℚ) * t := by rw [sum_const, nsmul_eq_mul]
      _ ≤ k * t := mul_le_mul_of_nonneg_right (by exact_mod_cast few i) pos
  have total : (∑ i ∈ D, w i * ∑ j ∈ neighborhood A D i, w j) ≤
      ∑ i ∈ D, w i * (2 * (k : ℚ) * t) := by
    refine (sum_le_sum fun i _ ↦ localBound i).trans ?_
    simp only [sum_add_distrib]
    rw [sum_comm (s := D) (t := D) (f := fun i j ↦ charge j i), ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    exact (add_le_add (row i) (row i)).trans_eq (by ring)
  by_contra! heavy
  have live : ∃ i ∈ D, 0 < w i := by
    by_contra! none
    obtain ⟨i, hi⟩ := nonempty
    have zero : (∑ j ∈ neighborhood A D i, w j) ≤ 0 :=
      sum_nonpos fun j hj ↦ none j (mem_filter.mp hj).1
    exact (heavy i hi).not_ge (zero.trans (by positivity))
  obtain ⟨i, hi, positiveI⟩ := live
  exact total.not_gt (sum_lt_sum
    (fun j hj ↦ mul_le_mul_of_nonneg_left (heavy j hj).le (nn j))
    ⟨i, hi, mul_lt_mul_of_pos_left (heavy i hi) positiveI⟩)

end GroupOptimization.GeneralDeltaIP.Piercing

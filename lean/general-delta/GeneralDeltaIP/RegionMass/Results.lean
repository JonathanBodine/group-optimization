import GeneralDeltaChallenges.Regions

/-! # Bounding the mass of overlapping regions

Each index contributes to at least one member of the cover. Repeated
contributions can only increase the sum for nonnegative weights.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset
open scoped Classical

/-- A uniform bound on the weight covered by one member gives a
total bound proportional to the number of members. -/
theorem mass_of_cover {ι V : Type} [Fintype ι] [DecidableEq V] {w : ι → ℝ}
    (nn : ∀ i, 0 ≤ w i) (C : Finset V) (P : V → ι → Prop)
    (hit : ∀ i, ∃ v ∈ C, P v i) {B : ℝ}
    (bound : ∀ v ∈ C, ∑ i ∈ univ.filter (fun i ↦ P v i), w i ≤ B) :
    ∑ i, w i ≤ C.card * B := by
  calc
    _ ≤ ∑ v ∈ C, ∑ i ∈ univ.filter (fun i ↦ P v i), w i := by
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      obtain ⟨v, hv, hvi⟩ := hit i
      have pos (a) (_ : a ∈ C) : 0 ≤ if P a i then w i else 0 := by
        split
        · exact nn i
        · exact le_rfl
      exact (ite_eq_left hvi : (if P v i then w i else 0) = w i).symm.trans_le
        (single_le_sum pos hv)
    _ ≤ ∑ _v ∈ C, B := sum_le_sum bound
    _ = C.card * B := by simp

/-- Counting the indices satisfying both predicates twice is an upper bound. -/
theorem mass_union {ι : Type} [Fintype ι] {w : ι → ℝ}
    (nn : ∀ i, 0 ≤ w i) (P Q : ι → Prop) :
    (∑ i ∈ univ.filter (fun i ↦ P i ∨ Q i), w i) ≤
      (∑ i ∈ univ.filter P, w i) + ∑ i ∈ univ.filter Q, w i := by
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hp : P i <;> by_cases hq : Q i <;> simp [hp, hq, nn i]

end GroupOptimization.GeneralDeltaIP.Packing

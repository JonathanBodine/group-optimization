import GeneralDeltaChallenges.Displays
import GeneralDeltaIP.RegionMass.Results

/-! # Restricting a packing to selected circuits or charging a set of traces -/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Matrix Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {n : ℕ} {w : ι → ℝ}
  {g : ι → Fin n → ℝ} {L B : ℝ}

theorem LimitedLoad.restrict {P : (Fin n → ℝ) → Prop} (bound : LimitedLoad P L B)
    (nn : ∀ i, 0 ≤ w i) (unit : ∀ i j, g i j = 0 ∨ |g i j| = 1)
    (load : ∀ j, (∑ i, if g i j = 0 then 0 else w i) ≤ L)
    (A : Finset ι) (good : ∀ i ∈ A, P (g i)) : ∑ i ∈ A, w i ≤ B := by
  rw [← sum_coe_sort]
  refine bound (fun i : A ↦ g i) (fun i ↦ w i) (fun i ↦ good i i.property)
    (fun i ↦ nn i) (fun i ↦ unit i) (fun j ↦ ?_)
  let cost (i) := if g i j = 0 then 0 else w i
  rw [show (∑ i : A, if g i.val j = 0 then 0 else w i.val) = ∑ i ∈ A, cost i from
    sum_coe_sort A cost]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ A) ?_) (load j)
  intro i _ _
  unfold cost
  split
  · exact le_rfl
  exact nn i

theorem trace_charge (nn : ∀ i, 0 ≤ w i)
    (load : ∀ j, (∑ i, if g i j = 0 then 0 else w i) ≤ L)
    (Z : Finset (Fin n)) (A : Finset ι)
    (hit : ∀ i ∈ A, ∃ j ∈ Z, g i j ≠ 0) : ∑ i ∈ A, w i ≤ Z.card * L := by
  let cost j i := if g i j = 0 then 0 else w i
  have pos (j i) : 0 ≤ cost j i := by unfold cost; split <;> simp [nn i]
  calc
    _ ≤ ∑ i ∈ A, ∑ j ∈ Z, cost j i := by
      apply sum_le_sum
      intro i hi
      obtain ⟨j,hj,ne⟩ := hit i hi
      have eq : cost j i = w i := by simp [cost,ne]
      exact eq.symm.trans_le (single_le_sum (fun a _ ↦ pos a i) hj)
    _ ≤ ∑ _j ∈ Z, L := by
      rw [sum_comm]
      exact sum_le_sum fun j _ ↦ le_trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun i _ _ ↦ pos j i)) (load j)
    _ = _ := by simp

end GroupOptimization.GeneralDeltaIP.Packing

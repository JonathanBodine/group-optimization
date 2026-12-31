import GeneralDeltaChallenges.Energy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the two signs at one column

At a fresh position, separate the subsets according to their choice of
column. The parallelogram identity then removes that sign, contributing
exactly a factor of two. The induction allows arbitrary fixed columns.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP

namespace Energy

open Finset Matrix

variable {ι R : Type} [DecidableEq ι] [Fintype ι] [CommRing R]
  (M : Matrix ι ι R) (I : Finset ι) (a b : ι → ι → R)

def sumSq : R := ∑ H ∈ I.powerset, coeff M I a b H ^ 2

theorem sumSq_insert {j : ι} (hj : j ∉ I) :
    sumSq M (insert j I) a b =
      sumSq (M.updateCol j (a j)) I a b + sumSq (M.updateCol j (b j)) I a b := by
  unfold sumSq coeff
  rw [sum_powerset_insert hj]
  congr 1
  · refine sum_congr rfl fun H hH ↦ ?_
    have hjH := notMem_mono (mem_powerset.mp hH) hj
    congr 2
    ext i k
    by_cases hk : k = j
    · subst k
      simp [columns, hj, hjH]
    · simp [columns, hk, updateCol_ne]
  · refine sum_congr rfl fun H _ ↦ ?_
    congr 2
    ext i k
    by_cases hk : k = j
    · subst k
      simp [columns, hj]
    · simp [columns, hk, updateCol_ne]

theorem sumSq_updateCol {j : ι} (hj : j ∉ I) (u v : ι → R) :
    sumSq (M.updateCol j (u + v)) I a b + sumSq (M.updateCol j (u - v)) I a b =
      2 * (sumSq (M.updateCol j u) I a b + sumSq (M.updateCol j v) I a b) := by
  unfold sumSq coeff
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun H _ ↦ ?_
  have move (c : ι → R) :
      columns (M.updateCol j c) I a b H = (columns M I a b H).updateCol j c := by
    ext i k
    by_cases hk : k = j
    · subst k
      simp [columns, hj]
    · simp [columns, hk, updateCol_ne]
  have hsub : u - v = u + (-1 : R) • v := by rw [neg_one_smul, sub_eq_add_neg]
  simp only [move, hsub, det_updateCol_add, det_updateCol_smul]
  ring

/-- Integer averaging can be avoided entirely. The identity holds even
over a commutative ring where two is not invertible. -/
theorem sumSq_signed :
    sumSq M I (a + b) (a - b) = 2 ^ I.card * sumSq M I a b := by
  induction I using Finset.induction_on generalizing M with
  | empty => simp [sumSq, coeff, columns]
  | @insert j I hj ih =>
    rw [sumSq_insert M I _ _ hj, Pi.add_apply, Pi.sub_apply, ih, ih, ← mul_add,
      sumSq_updateCol M I a b hj, sumSq_insert M I a b hj, card_insert_of_notMem hj,
      pow_succ, mul_assoc]

theorem sumSq_le (A : Matrix ι ι ℤ) (x y : ι → ι → ℤ) (D : ℕ)
    (h : ∀ H ∈ I.powerset, |coeff A I (x + y) (x - y) H| ≤ (D : ℤ)) :
    sumSq A I x y ≤ (D : ℤ) ^ 2 := by
  apply le_of_mul_le_mul_left _ (show (0 : ℤ) < 2 ^ I.card by positivity)
  rw [← sumSq_signed]
  calc
    _ ≤ ∑ _H ∈ I.powerset, (D : ℤ) ^ 2 := by
      refine sum_le_sum fun H hH ↦ ?_
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h H hH) 2
    _ = _ := by simp [card_powerset]

/-- Every nonzero integer contributes at least one to the energy. -/
theorem support_le {α : Type} (s : Finset α) (d : α → ℤ) :
    ((s.filter fun i ↦ d i ≠ 0).card : ℤ) ≤ ∑ i ∈ s, d i ^ 2 := by
  calc
    _ = ∑ _i ∈ s.filter (fun i ↦ d i ≠ 0), (1 : ℤ) := by simp
    _ ≤ _ := by
      rw [sum_filter]
      refine sum_le_sum fun i _ ↦ ?_
      split
      · next hi => exact Int.add_one_le_of_lt (sq_pos_of_ne_zero hi)
      · exact sq_nonneg _

end Energy

theorem determinantEnergy : DeterminantEnergy := by
  intro ι _ _ M I a b
  refine ⟨Energy.sumSq_signed M I a b, ?_⟩
  intro D h
  have hD := Energy.sumSq_le I M a b D h
  refine ⟨hD, ?_⟩
  exact_mod_cast (Energy.support_le I.powerset (Energy.coeff M I a b)).trans hD

end GroupOptimization.GeneralDeltaIP

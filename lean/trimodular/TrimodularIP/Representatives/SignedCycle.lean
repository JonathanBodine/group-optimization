import TrimodularIP.Representatives.BalancedSigns

/-!
# The signed cycle determinant in Lemma 4.6, Step 2

A column has two nonzero entries a and b. Its edge sign is −ab.
The product of the edge signs around a negative cycle is −1. Individual
column products need not all be −1. Both the determinant expansion and
the sign convention below include the two-edge cycle.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives.SignedCycle

open Matrix Finset Equiv Function
open scoped Classical

variable {n : ℕ}

/-- If a permutation chooses either endpoint of each successive edge,
it must consistently choose the first endpoint or the second. -/
theorem twoChoices (σ : Perm (Fin n)) (h : ∀ i, σ i = i ∨ σ i = finRotate n i) :
    σ = 1 ∨ σ = finRotate n := by
  by_cases he : ∀ i, σ i = i
  · exact .inl (Equiv.ext he)
  push Not at he
  obtain ⟨i, hi⟩ := he
  let _ := i.neZero
  have ht (k : ℕ) : σ ((finRotate n)^[k] i) = finRotate n ((finRotate n)^[k] i) := by
    induction k with
    | zero => exact (h i).resolve_left hi
    | succ k ih =>
      rw [iterate_succ_apply']
      rcases h (finRotate n ((finRotate n)^[k] i)) with h'|h'
      · exact congrArg σ (σ.injective (h'.trans ih.symm)) |>.trans ih |>.trans
          (congrArg (finRotate n) (σ.injective (h'.trans ih.symm)).symm)
      exact h'
  right
  apply Equiv.ext
  intro j
  have hj : (finRotate n)^[(j-i).val] i = j := by
    rw [← finCycle_eq_finRotate_iterate, finCycle_apply, add_comm, sub_add_cancel]
  simpa only [hj] using ht (j-i).val

/-- Only the diagonal and the cyclic shift contribute to the expansion. -/
theorem expansion (M : Matrix (Fin n) (Fin n) ℤ) (hne : (1 : Perm (Fin n)) ≠ finRotate n)
    (h : ∀ i j, i ≠ j → i ≠ finRotate n j → M i j = 0) :
    M.det = (∏ i, M i i) + (-1 : ℤ)^(n-1) * ∏ i, M (finRotate n i) i := by
  let f (σ : Perm (Fin n)) : ℤ := (Perm.sign σ : ℤ) * ∏ i, M (σ i) i
  rw [det_apply']
  change ∑ σ, f σ = _
  have he : ∑ σ ∈ ({1, finRotate n} : Finset (Perm (Fin n))), f σ = ∑ σ, f σ := by
    refine sum_subset (subset_univ _) fun σ _ hσ ↦ ?_
    have hz : ∃ j, σ j ≠ j ∧ σ j ≠ finRotate n j := by
      by_contra! h'
      apply hσ
      simpa only [mem_insert, mem_singleton] using
        twoChoices σ (fun j ↦ or_iff_not_imp_left.mpr (h' j))
    obtain ⟨j,hj,hk⟩ := hz
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j) (h _ _ hj hk))
  rw [← he, sum_pair hne]
  simp [f,sign_finRotate]

/-- In particular some column product is +1, contrary to requiring −1
in every column of the negative cycle. -/
theorem columnProducts (a b : Fin n → ℤ) (ha : ∀ i, IsSign (a i)) (hb : ∀ i, IsSign (b i))
    (hneg : (∏ i, -(a i * b i)) = -1) :
    (∏ i, a i * b i) = (-1 : ℤ)^(n+1) ∧ ∃ i, a i * b i = 1 := by
  constructor
  · rw [prod_neg,card_univ,Fintype.card_fin] at hneg
    have he := congrArg ((-1 : ℤ)^n * ·) hneg
    rw [← mul_assoc,← mul_pow] at he
    simpa [pow_succ] using he
  · by_contra! he
    have ht (i : Fin n) : a i * b i = -1 := ((ha i).mul (hb i)).resolve_left (he i)
    simp [ht] at hneg

/-- With one edge per column and the two nonzero entries in the
corresponding endpoint rows, a negative cycle has determinant ±2. -/
theorem determinantTwo (M : Matrix (Fin n) (Fin n) ℤ) (hn : 0 < n)
    (hne : (1 : Perm (Fin n)) ≠ finRotate n)
    (h : ∀ i j, i ≠ j → i ≠ finRotate n j → M i j = 0)
    (ha : ∀ i, IsSign (M i i)) (hb : ∀ i, IsSign (M (finRotate n i) i))
    (hneg : (∏ i, -(M i i * M (finRotate n i) i)) = -1) :
    |M.det| = 2 := by
  have hp := (columnProducts _ _ ha hb hneg).1
  rw [prod_mul_distrib] at hp
  have hA : IsSign (∏ i, M i i) :=
    prod_induction _ _ (fun _ _ ↦ IsSign.mul) (.inl rfl) (fun i _ ↦ ha i)
  have he : (-1 : ℤ)^(n-1) = (-1 : ℤ)^(n+1) := by
    conv_rhs => rw [show n+1 = n-1+2 by omega, pow_add]
    norm_num
  have ht : (-1 : ℤ)^(n-1) * (∏ i, M (finRotate n i) i) = ∏ i, M i i := by
    rw [← he] at hp
    rw [mul_comm] at hp
    rw [← hp, mul_assoc]
    have hB : IsSign (∏ i, M (finRotate n i) i) :=
      prod_induction _ _ (fun _ _ ↦ IsSign.mul) (.inl rfl) (fun i _ ↦ hb i)
    rw [mul_comm (∏ i, M i i),← mul_assoc,hB.sq,one_mul]
  rw [expansion M hne h,ht]
  rcases hA with hA|hA <;> rw [hA] <;> norm_num

end GroupOptimization.TrimodularIP.Representatives.SignedCycle

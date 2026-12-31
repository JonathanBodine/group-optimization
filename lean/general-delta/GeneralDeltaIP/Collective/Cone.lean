import GeneralDeltaChallenges.Collective

/-! # The collective support spans all supported kernel directions

Adding a sufficiently large multiple of a single positive witness
makes any supported kernel vector nonnegative. The sum of the coordinate
ratios gives such a multiple, including for empty support.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset
open scoped Classical

variable {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {F : Finset (Fin N)} {x : Fin N → ℝ}

theorem collective_subset (T : Matrix (Fin h) (Fin N) ℤ) (F : Finset (Fin N)) :
    collective T F ⊆ F := filter_subset _ _

theorem Cone.on_collective (hx : Cone T F x) : On (collective T F) x := by
  intro j hj
  by_cases mem : j ∈ F
  · exact le_antisymm (le_of_not_gt fun pos ↦ hj (mem_filter.mpr ⟨mem, x, hx, pos⟩))
      (hx.2.1 j)
  exact hx.1 j mem

theorem collective_positive (T : Matrix (Fin h) (Fin N) ℤ) (F : Finset (Fin N)) :
    ∃ y, Cone T F y ∧ ∀ j ∈ collective T F, 0 < y j := by
  choose u hu pos using fun j : collective T F ↦ (mem_filter.mp j.property).2
  refine ⟨∑ j, u j, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    rw [Finset.sum_apply]
    exact sum_eq_zero (fun j _ ↦ (hu j).1 i hi)
  · intro i
    rw [Finset.sum_apply]
    exact sum_nonneg (fun j _ ↦ (hu j).2.1 i)
  · rw [mulVec_sum]
    exact sum_eq_zero (fun j _ ↦ (hu j).2.2)
  intro i hi
  rw [Finset.sum_apply]
  exact (pos ⟨i, hi⟩).trans_le (single_le_sum (fun j _ ↦ (hu j).2.1 i) (mem_univ _))

theorem collective_shift (hx : On (collective T F) x) (ht : realMatrix T *ᵥ x = 0) :
    ∃ z, Cone T F z ∧ Cone T F (x + z) := by
  obtain ⟨y, hy, pos⟩ := collective_positive T F
  let k := ∑ i ∈ collective T F, |x i| / y i
  have nn (i) (hi : i ∈ collective T F) : 0 ≤ |x i| / y i :=
    div_nonneg (abs_nonneg _) (pos i hi).le
  have kn : 0 ≤ k := sum_nonneg nn
  have hz : Cone T F (k • y) := by
    refine ⟨fun i hi ↦ by simp [hy.1 i hi], fun i ↦ mul_nonneg kn (hy.2.1 i), ?_⟩
    rw [mulVec_smul, hy.2.2, smul_zero]
  refine ⟨k • y, hz, ?_, ?_, ?_⟩
  · intro i hi
    rw [Pi.add_apply, hx i (mt (fun mem ↦ collective_subset T F mem) hi), hz.1 i hi, add_zero]
  · intro i
    rw [Pi.add_apply]
    by_cases hi : i ∈ collective T F
    · have bound : |x i| ≤ k * y i := (div_le_iff₀ (pos i hi)).mp (single_le_sum nn hi)
      rw [add_comm]
      exact neg_le_iff_add_nonneg.mp ((neg_le_abs _).trans bound)
    rw [hx i hi, zero_add]
    exact hz.2.1 i
  rw [mulVec_add, ht, hz.2.2, add_zero]

end GroupOptimization.GeneralDeltaIP.Gain

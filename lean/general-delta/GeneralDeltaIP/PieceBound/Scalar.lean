import GeneralDeltaChallenges.PieceBound

/-! # Short cancellations at a single coordinate

A nonzero balanced family contains opposite signs. When the entries
are bounded by two, these signs either cancel or leave a unit
imbalance. A third entry against the imbalance yields a cancelling
pair or a cancelling triple.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.PieceBound

open Finset

variable {J : Type} {A : Finset J} {x : J → ℤ}

theorem opposite (zero : ∑ i ∈ A, x i = 0) (nz : ∃ i ∈ A, x i ≠ 0) :
    (∃ i ∈ A, 0 < x i) ∧ (∃ j ∈ A, x j < 0) := by
  obtain ⟨i, hi, ne⟩ := nz
  constructor
  · by_contra! none
    exact ne ((sum_eq_zero_iff_of_nonpos none).mp zero i hi)
  by_contra! none
  exact ne ((sum_eq_zero_iff_of_nonneg none).mp zero i hi)

private theorem pair [DecidableEq J] {i j : J} (hi : i ∈ A) (hj : j ∈ A)
    (ne : i ≠ j) (nz : x i ≠ 0) (eq : x i + x j = 0) :
    ∃ G ⊆ A, 1 < G.card ∧ G.card ≤ 3 ∧ (∀ k ∈ G, x k ≠ 0) ∧ ∑ k ∈ G, x k = 0 := by
  refine ⟨{i,j}, by simp [insert_subset_iff, hi, hj], by simp [ne], by simp [ne], ?_,
    by simp [ne, eq]⟩
  have : x j ≠ 0 := by omega
  simp [nz, this]

theorem cancel (zero : ∑ i ∈ A, x i = 0) (small : ∀ i ∈ A, |x i| ≤ 2)
    (nz : ∃ i ∈ A, x i ≠ 0) :
    ∃ G ⊆ A, 1 < G.card ∧ G.card ≤ 3 ∧ (∀ k ∈ G, x k ≠ 0) ∧ ∑ k ∈ G, x k = 0 := by
  classical
  obtain ⟨⟨i, hi, pi⟩, ⟨j, hj, nj⟩⟩ := opposite zero nz
  have ne : i ≠ j := fun h ↦ pi.not_ge (h.symm ▸ nj.le)
  by_cases eq : x i + x j = 0
  · exact pair hi hj ne pi.ne' eq
  let R := (A.erase i).erase j
  have total : ∑ k ∈ R, x k = 0 - x i - x j := by
    rw [show R = (A.erase i).erase j from rfl, sum_erase_eq_sub (mem_erase.mpr ⟨ne.symm,hj⟩),
      sum_erase_eq_sub hi, zero]
  have third : ∃ k ∈ R, (x i + x j < 0 ∧ 0 < x k) ∨ (0 < x i + x j ∧ x k < 0) := by
    by_contra! none
    rcases lt_or_gt_of_ne eq with lt | gt
    · have le : ∑ k ∈ R, x k ≤ 0 := sum_nonpos fun k hk ↦ by have := none k hk; tauto
      omega
    have le : 0 ≤ ∑ k ∈ R, x k := sum_nonneg fun k hk ↦ by have := none k hk; tauto
    omega
  obtain ⟨k, hk, sign⟩ := third
  obtain ⟨kj, hk⟩ := mem_erase.mp hk
  obtain ⟨ki, hk⟩ := mem_erase.mp hk
  have kn : x k ≠ 0 := by omega
  by_cases ik : x k + x i = 0
  · exact pair hk hi ki kn ik
  by_cases jk : x k + x j = 0
  · exact pair hk hj kj kn jk
  have := abs_le.mp (small i hi)
  have := abs_le.mp (small j hj)
  have := abs_le.mp (small k hk)
  have sum : x k + (x i + x j) = 0 := by omega
  exact ⟨{k,i,j}, by simp [insert_subset_iff,hk,hi,hj], by simp [ki,kj,ne], by simp [ki,kj,ne],
    by simp [kn,pi.ne',nj.ne], by simp [ki,kj,ne,sum]⟩

end GroupOptimization.GeneralDeltaIP.Flow.PieceBound

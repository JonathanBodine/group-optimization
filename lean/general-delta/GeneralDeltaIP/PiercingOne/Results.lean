import GeneralDeltaChallenges.PiercingTwo

/-! # Piercing heavy intervals by earliest right endpoints -/

namespace GroupOptimization.GeneralDeltaIP.Piercing

open Finset
open scoped Classical

theorem earliest : Earliest := by
  intro I P _ a b D valid
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl | nonempty
    · exact ⟨∅, by simp⟩
    obtain ⟨i, hi, least⟩ := D.exists_min_image b nonempty
    let E := D.filter fun j ↦ b i < a j
    have strict : E ⊂ D := by
      refine ⟨filter_subset _ _, fun sub ↦ ?_⟩
      exact (valid i hi).not_gt (mem_filter.mp (sub hi)).2
    obtain ⟨R, sub, apart, hit⟩ := ih E strict (fun j hj ↦ valid j (strict.1 hj))
    have sep (j) (hj : j ∈ R) : Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j)) := by
      have gap := (mem_filter.mp (sub hj)).2
      exact Set.disjoint_left.mpr fun x hx hy ↦ gap.not_ge (hy.1.trans hx.2)
    refine ⟨insert i R, insert_subset hi (sub.trans strict.1), ?_, ?_⟩
    · intro j hj k hk ne
      rcases mem_insert.mp hj with rfl | jR <;> rcases mem_insert.mp hk with rfl | kR
      · exact (ne rfl).elim
      · exact sep _ kR
      · exact (sep _ jR).symm
      exact apart jR kR ne
    intro j hj
    by_cases late : b i < a j
    · obtain ⟨k, hk, good⟩ := hit j (mem_filter.mpr ⟨hj, late⟩)
      exact ⟨k, mem_insert_of_mem hk, good⟩
    exact ⟨i, mem_insert_self _ _, le_of_not_gt late, least j hj⟩

theorem heavy : Heavy := by
  intro I P _ _ _ a b c valid nn
  let D := univ.filter fun i ↦ 1 ≤ 2 * mass c (Set.Icc (a i) (b i))
  obtain ⟨R, sub, apart, cover⟩ := earliest a b D (fun i _ ↦ valid i)
  refine ⟨b '' (R : Set I), ?_, ?_⟩
  · have bound (p : P) :
        (∑ i ∈ R, if p ∈ Set.Icc (a i) (b i) then c p else 0) ≤ c p := by
      by_cases hit : ∃ i ∈ R, p ∈ Set.Icc (a i) (b i)
      · obtain ⟨i, hi, hp⟩ := hit
        rw [sum_eq_single_of_mem i hi, ite_eq_left hp]
        intro j hj ne
        exact ite_eq_right (Set.disjoint_right.mp (apart hj hi ne) hp)
      push Not at hit
      rw [sum_eq_zero (fun j hj ↦ ite_eq_right (hit j hj))]
      exact nn p
    have upper : (∑ i ∈ R, mass c (Set.Icc (a i) (b i))) ≤ ∑ p, c p := by
      unfold mass
      rw [sum_comm]
      apply sum_le_sum
      intro p _
      convert bound p using 1
      exact sum_congr rfl fun _ _ ↦ by congr 1
    calc
      _ ≤ ((R : Set I).ncard : ℚ) := Nat.cast_le.mpr Set.ncard_image_le
      _ = ∑ _ ∈ R, (1 : ℚ) := by simp
      _ ≤ ∑ i ∈ R, 2 * mass c (Set.Icc (a i) (b i)) :=
        sum_le_sum fun i hi ↦ (mem_filter.mp (sub hi)).2
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left upper (by decide)
  intro i hi
  obtain ⟨j, hj, hit⟩ := cover i (mem_filter.mpr ⟨mem_univ _, hi⟩)
  exact ⟨b j, ⟨j, hj, rfl⟩, hit⟩

end GroupOptimization.GeneralDeltaIP.Piercing

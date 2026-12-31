import GeneralDeltaChallenges.RepairDisk
import GeneralDeltaIP.CliqueRepeated.Path

/-! # Differences and alternating colours along the disk boundary -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Function Relations Clique.Translates

theorem cycleLaws : CycleLaws := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro x zero
    refine ⟨x 0, ?_⟩
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have h : x i.castSucc + x (after n i.castSucc) = 0 := congrFun zero i.castSucc
      rw [after, Fin.lastCases_castSucc] at h
      exact ((by decide : ∀ a b : ZMod 2, a + b = 0 → b = a) _ _ h).trans ih
  · intro x
    change ∑ i, (x i + x (after n i)) = 0
    rw [Fin.sum_univ_castSucc]
    simp only [after, Fin.lastCases_castSucc, Fin.lastCases_last]
    rw [← telescope x, add_comm (x (Fin.last n)), CharTwo.add_self_eq_zero]
  · intro y total
    obtain ⟨x, read⟩ := prefixes (fun i : Fin n ↦ y i.castSucc)
    refine ⟨x, funext fun i ↦ ?_⟩
    change x i + x (after n i) = y i
    cases i using Fin.lastCases with
    | cast i => simpa only [after, Fin.lastCases_castSucc] using read i
    | last =>
      rw [Fin.sum_univ_castSucc] at total
      simp_rw [← read] at total
      rw [← telescope x] at total
      simp only [after, Fin.lastCases_last]
      exact (by decide : ∀ a b c : ZMod 2, a + b + c = 0 → b + a = c) _ _ _ total

theorem alternating : Alternating := by
  intro n x many
  let A := {i | x i ≠ x 0}
  have ne : A.Nonempty := by
    by_contra h
    have constant (i) : x i = x 0 := by
      by_contra hi
      exact h ⟨i, hi⟩
    have zero : cyclic n x = 0 := by
      funext i
      change x i + x (after n i) = 0
      rw [constant i, constant (after n i), CharTwo.add_self_eq_zero]
    simp [zero, wt] at many
  obtain ⟨j, hj, first⟩ := Set.exists_min_image A Fin.val A.toFinite ne
  obtain ⟨l, hl, last⟩ := Set.exists_max_image A Fin.val A.toFinite ne
  change x j ≠ x 0 at hj
  change x l ≠ x 0 at hl
  have pos : 0 < j := lt_of_le_of_ne (Fin.zero_le _) (fun h ↦ hj (congrArg x h.symm))
  have same (i) (hi : i ∈ A) : x i = x j :=
    (by decide : ∀ a b c : ZMod 2, a ≠ c → b ≠ c → a = b) _ _ _ hi hj
  by_cases gap : ∃ k, j < k ∧ k < l ∧ x k = x 0
  · obtain ⟨k, jk, kl, hk⟩ := gap
    exact ⟨0, j, k, l, pos, jk, kl, hk.symm, (same l hl).symm, hj.symm⟩
  have inside (i) : i ∈ A ↔ j.val ≤ i.val ∧ i.val ≤ l.val := by
    refine ⟨fun hi ↦ ⟨first i hi, last i hi⟩, ?_⟩
    intro h
    by_cases ij : i = j
    · exact ij.symm ▸ hj
    by_cases il : i = l
    · exact il.symm ▸ hl
    exact fun eq ↦ gap ⟨i, by omega, by omega, eq⟩
  let before : Fin (n+1) := ⟨j.val - 1, by omega⟩
  have cover : support (cyclic n x) ⊆ {before, l} := by
    intro i hi
    change x i + x (after n i) ≠ 0 at hi
    by_contra out
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at out
    have left : i.val ≠ j.val - 1 := fun eq ↦ out.1 (Fin.ext eq)
    have right : i.val ≠ l.val := fun eq ↦ out.2 (Fin.ext eq)
    have iff : i ∈ A ↔ after n i ∈ A := by
      rw [inside, inside]
      cases i using Fin.lastCases with
      | last =>
        simp only [after, Fin.lastCases_last, Fin.val_last, Fin.val_zero] at right ⊢
        omega
      | cast i =>
        simp only [after, Fin.lastCases_castSucc, Fin.val_castSucc, Fin.val_succ] at left right ⊢
        omega
    apply hi
    by_cases h : i ∈ A
    · rw [same i h, same _ (iff.mp h), CharTwo.add_self_eq_zero]
    have h' := mt iff.mpr h
    simp only [A, Set.mem_ofPred_eq, ne_eq, not_not] at h h'
    rw [h, h', CharTwo.add_self_eq_zero]
  exact False.elim <| (not_le.mpr many) ((Set.ncard_le_ncard cover).trans
    ((Set.ncard_insert_le ..).trans (by simp)))

end GroupOptimization.GeneralDeltaIP.PairRepair

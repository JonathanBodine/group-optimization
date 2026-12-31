import GeneralDeltaChallenges.MatesSum

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset
open scoped Classical

variable {I V : Type} [AddCommGroup V] {m : ℕ}

private theorem nextPrefix (A : Fin (m+1) → V) (j : Fin m) :
    prefixAt A j.succ = A j.castSucc + prefixAt A j.castSucc := by
  apply sub_eq_iff_eq_add.mp
  unfold prefixAt
  rw [← sum_sub_distrib, sum_eq_single_of_mem j.castSucc (mem_univ _)]
  · simp
  intro i _ ne
  have same : i < j.succ ↔ i < j.castSucc := by
    simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
    have : i.val ≠ j.val := fun eq ↦ ne (Fin.ext eq)
    omega
  simp only [same, sub_self]

private theorem lastPrefix (A : Fin (m+1) → V) :
    (∑ j, A j) = A (Fin.last m) + prefixAt A (Fin.last m) := by
  apply sub_eq_iff_eq_add.mp
  unfold prefixAt
  rw [← sum_sub_distrib, sum_eq_single_of_mem (Fin.last m) (mem_univ _)]
  · simp
  intro i _ ne
  rw [ite_eq_left (lt_of_le_of_ne (Fin.le_last i) ne), sub_self]

private theorem cancelGaps (D : Fin (m+1) → I → V) (u : Fin (m+1) → I)
    (zero : (∑ j, D j) = 0)
    (change : ∀ j : Fin m, prefixAt D j.succ = 0 ∨ u j.castSucc = u j.succ) :
    (∑ j, D j (u j)) = 0 := by
  let E (j) := D j (u j)
  have partialEval (i : Fin (m+1)) : prefixAt E i = prefixAt D i (u i) := by
    induction i using Fin.induction with
    | zero => simp [prefixAt]
    | succ j ih =>
      rw [nextPrefix, ih]
      have same : prefixAt D j.succ (u j.castSucc) = prefixAt D j.succ (u j.succ) := by
        rcases change j with h | h
        · simp [h]
        · rw [h]
      rw [← same, nextPrefix, Pi.add_apply]
  change (∑ j, E j) = 0
  rw [lastPrefix, partialEval]
  rw [lastPrefix] at zero
  exact congrFun zero (u (Fin.last m))

theorem gapSum : GapSum := by
  intro I V _ n m e A B u inc retained prefixes total stable
  let C (j) := if j ∈ Set.range e then B j else 0
  have off (j) (miss : j ∉ Set.range e) : C j = 0 := ite_eq_right miss
  have hit (i) : A i = C (e i) :=
    (retained i).trans (ite_eq_left (Set.mem_range_self i)).symm
  have sum : (∑ i, A i) = ∑ j, C j := Fintype.sum_of_injective e inc.injective A C off hit
  have pre (i) : prefixAt A i = prefixAt C (e i) := by
    unfold prefixAt
    refine Fintype.sum_of_injective e inc.injective _ _ ?_ ?_
    · intro j miss
      simp [off j miss]
    intro j
    simp only [inc.lt_iff_lt, hit]
  let D := B - C
  have zero : (∑ j, D j) = 0 := by
    simp only [D, Pi.sub_apply, sum_sub_distrib, ← total, ← sum, sub_self]
  have change (j : Fin m) : prefixAt D j.succ = 0 ∨ u j.castSucc = u j.succ := by
    by_cases used : j.succ ∈ Set.range e
    · left
      obtain ⟨i, hi⟩ := used
      rw [← hi]
      have eq : prefixAt D (e i) = prefixAt B (e i) - prefixAt C (e i) := by
        unfold prefixAt
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun l _ ↦ ?_
        split <;> simp [D]
      rw [eq, ← prefixes, ← pre, sub_self]
    exact .inr (stable j used)
  have gaps := cancelGaps D u zero change
  simp only [D, Pi.sub_apply, sum_sub_distrib, sub_eq_zero] at gaps
  rw [gaps]
  symm
  refine Fintype.sum_of_injective e inc.injective _ _ ?_ ?_
  · intro j miss
    rw [off j miss]
    rfl
  intro i
  rw [hit]

end GroupOptimization.GeneralDeltaIP.Mates

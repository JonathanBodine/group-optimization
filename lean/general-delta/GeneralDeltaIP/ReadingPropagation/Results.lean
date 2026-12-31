import GeneralDeltaIP.ReadingPropagation.Row

/-! # Simultaneous extension by the first usable reading at each new coordinate -/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Finset Matrix
open scoped Classical

variable {N m : ℕ} {A : Matrix (Fin N) (Fin m) ℤ} {a : State m N}

private theorem describe (h : Sound A a) (i : Fin m) :
    (∃ e, usable A a.S i e ∧ i ∈ (extend A a).S ∧
      ∀ k, (extend A a).R i k = update A a i e k) ∨
    ((i ∈ (extend A a).S ↔ i ∈ a.S) ∧ ∀ k, (extend A a).R i k = a.R i k) := by
  by_cases hit : ∃ e, usable A a.S i e
  · let F := univ.filter (usable A a.S i)
    have ne : F.Nonempty := hit.imp fun _ hu ↦ mem_filter.mpr ⟨mem_univ _, hu⟩
    let e := F.min' ne
    have ok : usable A a.S i e := (mem_filter.mp (min'_mem F ne)).2
    have chosen : first A a.S i e := ⟨ok, fun f hf ↦
      min'_le F f (mem_filter.mpr ⟨mem_univ _, hf⟩)⟩
    refine Or.inl ⟨e, ok, mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _, hit⟩)), ?_⟩
    intro k
    simp only [extend, of_apply, h.free i ok.1, zero_add]
    rw [sum_eq_single_of_mem e (mem_univ e)]
    · simp [chosen]
    intro f _ diff
    have miss : ¬ first A a.S i f := fun hf ↦
      diff (le_antisymm (hf.2 e ok) (chosen.2 f hf.1))
    simp [miss]
  have miss (e) : ¬ first A a.S i e := fun he ↦ hit ⟨e, he.1⟩
  exact Or.inr ⟨by simp [extend, reached, hit], fun k ↦ by simp [extend, miss]⟩

theorem extendSound : ExtendSound := by
  intro m N A simple a h
  have keep : a.S ⊆ (extend A a).S := subset_union_left
  constructor
  · intro i hi j
    rw [Matrix.mul_apply]
    rcases describe h i with ⟨e, ok, _, eq⟩|⟨iff,eq⟩
    · simp_rw [eq]
      exact Propagation.solve h (simple e) ok j
    simp_rw [eq]
    exact h.left i (iff.mp hi) j
  · intro i k
    rcases describe h i with ⟨e, ok, _, eq⟩|⟨_,eq⟩
    · rw [eq]
      exact Propagation.small h (simple e) ok k
    rw [eq]
    exact h.small i k
  · intro i hi k
    rcases describe h i with ⟨_, _, inside, _⟩|⟨_,eq⟩
    · exact (hi inside).elim
    rw [eq, h.free i (fun mem ↦ hi (keep mem))]
  · intro i k nz j coeff
    rcases describe h i with ⟨e, ok, inside, eq⟩|⟨_,eq⟩
    · by_cases same : e = k
      · subst k
        by_cases ji : j = i
        · exact ji.symm ▸ inside
        exact keep (ok.2.2 j ji coeff)
      by_contra out
      have old : j ∉ a.S := fun mem ↦ out (keep mem)
      apply nz
      rw [eq, update, ite_eq_right same, Propagation.unused h old coeff, sub_self, mul_zero]
    rw [eq] at nz
    exact keep (h.used i k nz j coeff)

end GroupOptimization.GeneralDeltaIP.Gain.Reading

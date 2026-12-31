import GeneralDeltaChallenges.PositivePacking

/-!
# Shortening a family without changing its group sum

In a smallest subfamily with the prescribed group sum, no two
nonempty prefixes have the same sum. Otherwise removing their
difference leaves a smaller witness.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

theorem short_remainder {G : Type} [AddCommGroup G] [Fintype G] {N m : ℕ}
    (f : Fin m → Fin N → ℤ) (L : (Fin N → ℤ) →+ G) :
    ∃ s : Finset (Fin m), s.card ≤ Fintype.card G ∧ L (∑ j ∈ s, f j) = L (∑ j, f j) := by
  classical
  let total (s : Finset (Fin m)) := L (∑ j ∈ s, f j)
  let candidates := univ.filter (fun s ↦ total s = total univ)
  obtain ⟨s, hs, best⟩ := candidates.exists_min_image Finset.card
    ⟨univ, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have eq := (mem_filter.mp hs).2
  refine ⟨s, ?_, eq⟩
  let pref (i : s) := s.filter (· ≤ i.val)
  have sep (i j : s) (lt : i < j) : total (pref i) ≠ total (pref j) := by
    intro same
    have sub : pref i ⊆ pref j := by
      intro k hk
      obtain ⟨h, le⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨h, le.trans lt.le⟩
    have rem : pref j \ pref i ⊆ s := sdiff_subset.trans (filter_subset ..)
    have ne : (pref j \ pref i).Nonempty :=
      ⟨j.val, mem_sdiff.mpr ⟨mem_filter.mpr ⟨j.property, le_rfl⟩,
        fun h ↦ lt.not_ge (mem_filter.mp h).2⟩⟩
    apply (card_lt_card (sdiff_ssubset rem ne)).not_ge
    apply best
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    unfold total at same eq ⊢
    rw [sum_sdiff_eq_sub rem, sum_sdiff_eq_sub sub, map_sub, map_sub, same, sub_self, sub_zero, eq]
  have inj : Function.Injective (total ∘ pref) := by
    intro i j he
    exact le_antisymm (le_of_not_gt fun h ↦ sep j i h he.symm)
      (le_of_not_gt fun h ↦ sep i j h he)
  simpa using Fintype.card_le_of_injective _ inj

end GroupOptimization.GeneralDeltaIP.Gain

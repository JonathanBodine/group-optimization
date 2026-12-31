import GroupOptimization.GroupConstrainedIP.Lemmas.IntegerSummands

/-! # Partitioning a zero sum

Apply Paper II's short zero-sum lemma to obtain disjoint blocks. Keeping
the partition as a finite set permits selecting arbitrary subfamilies.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset

theorem zero_blocks {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G]
    (s : Finset ι) (γ : ι → G) (hz : ∑ i ∈ s, γ i = 0) :
    ∃ p : Finset (Finset ι), (p : Set (Finset ι)).PairwiseDisjoint id ∧
      p.biUnion id = s ∧ ∀ u ∈ p, u.Nonempty ∧ u.card ≤ Fintype.card G ∧
        ∑ i ∈ u, γ i = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, by simp⟩
    obtain ⟨t, ht, hne, hc, he⟩ := GroupConstrainedIP.Stages.Balance.small_group hs hz
    obtain ⟨p, hd, hu, hb⟩ := ih (s \ t) (sdiff_ssubset ht hne)
      (by rw [sum_sdiff_eq_sub ht, hz, he, sub_self])
    refine ⟨insert t p, ?_, ?_, ?_⟩
    · rw [coe_insert]
      apply hd.insert
      intro u hu' _
      have hsub : id u ⊆ s \ t := hu ▸ subset_biUnion_of_mem id (show u ∈ p from hu')
      exact disjoint_sdiff.mono_right hsub
    · rw [biUnion_insert, hu, id_eq, union_sdiff_of_subset ht]
    · intro u hu'
      rcases mem_insert.mp hu' with rfl | h
      · exact ⟨hne, hc, he⟩
      · exact hb u h

end GroupOptimization.GeneralDeltaIP.Gain

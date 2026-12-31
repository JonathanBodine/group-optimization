import GeneralDeltaChallenges.Regions
import GeneralDeltaIP.SetPacking.Results

/-!
# Covering a family by its smallest occupied regions

Select a smallest region containing a remaining support. Every support
meeting it is central there or crosses it. A support inside the region
can be added to any packing disjoint from the region, so recursion
on those disjoint supports costs one less.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset

private theorem cover_family {V : Type} [DecidableEq V] [Fintype V]
    {k : ℕ} (R : Finset (Finset V)) (root : univ ∈ R) (P : Finset V → Prop)
    (lim : Limit P k) :
    ∃ C ⊆ R, C.card ≤ k ∧ ∀ S, P S → ∃ B ∈ C, Crosses S B ∨ Central R B S := by
  classical
  induction k generalizing P with
  | zero =>
    refine ⟨∅, empty_subset _, le_rfl, fun S hs ↦ ?_⟩
    have := lim 1 (fun _ ↦ S) (fun _ ↦ hs)
      (fun i j ne ↦ (ne (Subsingleton.elim i j)).elim)
    omega
  | succ k ih =>
    by_cases ex : ∃ S, P S
    · obtain ⟨S, hS⟩ := ex
      let occupied := R.filter (fun B ↦ ∃ A, P A ∧ A ⊆ B)
      obtain ⟨B, hB, best⟩ := occupied.exists_min_image Finset.card
        ⟨univ, mem_filter.mpr ⟨root, S, hS, subset_univ _⟩⟩
      obtain ⟨br, A, ha, ab⟩ := mem_filter.mp hB
      have smaller : Limit (fun T ↦ P T ∧ Disjoint B T) k := by
        intro n f hf pw
        exact lim.beside ha n f (fun i ↦ ⟨(hf i).1, (hf i).2.mono_left ab⟩) pw
      obtain ⟨C, sub, size, cover⟩ := ih _ smaller
      refine ⟨insert B C, insert_subset br sub,
        (card_insert_le B C).trans (Nat.succ_le_succ size), fun T ht ↦ ?_⟩
      by_cases away : Disjoint B T
      · obtain ⟨D, hd, good⟩ := cover T ⟨ht, away⟩
        exact ⟨D, mem_insert_of_mem hd, good⟩
      refine ⟨B, mem_insert_self .., ?_⟩
      by_cases tb : T ⊆ B
      · refine Or.inr ⟨tb, fun D hd proper td ↦ ?_⟩
        exact (card_lt_card proper).not_ge (best D (mem_filter.mpr ⟨hd, T, ht, td⟩))
      · obtain ⟨v, vb, vt⟩ := not_disjoint_iff.mp away
        exact Or.inl ⟨⟨v, mem_inter.mpr ⟨vt, vb⟩⟩, tb⟩
    · exact ⟨∅, empty_subset _, Nat.zero_le _, fun S hs ↦ (ex ⟨S, hs⟩).elim⟩

theorem regionCover : RegionCover := by
  intro V ι _ _ _ k R f root _ lim
  obtain ⟨C, sub, size, cover⟩ := cover_family R root _ lim
  exact ⟨C, sub, size, fun i ↦ cover (f i) ⟨i, rfl⟩⟩

end GroupOptimization.GeneralDeltaIP.Packing

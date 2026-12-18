module

public import Mathlib

@[expose] public section

namespace GroupOptimization.IP

open Finset

variable {ι G : Type*} [AddCommGroup G]

private def sums [DecidableEq G] (a : ι → G) (s : Finset ι) : Finset G :=
  s.powerset.image fun t ↦ ∑ i ∈ t, a i

private theorem mem_sums [DecidableEq G] {a : ι → G} {s : Finset ι} {g : G} :
    g ∈ sums a s ↔ ∃ t ⊆ s, ∑ i ∈ t, a i = g := by
  simp [sums]

/-- Every realizable sum has a representation strictly shorter than the number
of different subset sums. An extra term is needed only if that number grows. -/
private theorem short_representation [DecidableEq G] (a : ι → G) (s : Finset ι) :
    ∀ g ∈ sums a s, ∃ t ⊆ s, (∑ i ∈ t, a i) = g ∧ t.card < (sums a s).card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro g hg
    obtain ⟨t, ht, rfl⟩ := mem_sums.mp hg
    refine ⟨t, ht, rfl, ?_⟩
    rw [Finset.subset_empty.mp ht, card_empty]
    exact card_pos.mpr ⟨_, hg⟩
  | @insert i s hi ih =>
    intro g hg
    have hsub : sums a s ⊆ sums a (insert i s) := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := mem_sums.mp hx
      exact mem_sums.mpr ⟨w, hw.trans (subset_insert _ _), rfl⟩
    by_cases old : g ∈ sums a s
    · obtain ⟨t, ht, he, hc⟩ := ih _ old
      exact ⟨t, ht.trans (subset_insert _ _), he, hc.trans_le (card_le_card hsub)⟩
    have grow : (sums a s).card < (sums a (insert i s)).card :=
      card_lt_card ⟨hsub, fun h ↦ old (h hg)⟩
    obtain ⟨u, hu, rfl⟩ := mem_sums.mp hg
    have hmem : i ∈ u := by
      by_contra no
      apply old
      refine mem_sums.mpr ⟨u, ?_, rfl⟩
      intro j hj
      exact (mem_insert.mp (hu hj)).resolve_left fun e ↦ no (e ▸ hj)
    have hle : u.erase i ⊆ s := by
      intro j hj
      exact (mem_insert.mp (hu (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
    obtain ⟨t, ht, he, hc⟩ := ih _ (mem_sums.mpr ⟨_, hle, rfl⟩)
    have hnot : i ∉ t := fun h ↦ hi (ht h)
    refine ⟨insert i t, insert_subset_insert i ht, ?_, ?_⟩
    · rw [sum_insert hnot, he, add_sum_erase _ _ hmem]
    · rw [card_insert_of_notMem hnot]
      omega

/-- Fewer than the group order many summands suffice to retain the total label. -/
theorem short_subsum [Fintype G] (a : ι → G) (s : Finset ι) :
    ∃ t ⊆ s, (∑ i ∈ t, a i) = ∑ i ∈ s, a i ∧ t.card < Fintype.card G := by
  classical
  obtain ⟨t, ht, he, hc⟩ :=
    short_representation a s _ (mem_sums.mpr ⟨s, subset_rfl, rfl⟩)
  exact ⟨t, ht, he, hc.trans_le (card_le_univ _)⟩

end GroupOptimization.IP

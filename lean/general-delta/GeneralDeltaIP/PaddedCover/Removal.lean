import GeneralDeltaIP.PaddedCover.Balls

/-!
# A stable deletion around a shortest walk

For a shortest walk from a vertex to its distinct reverse, use balls
of radius one quarter of its length. Six segments suffice. Add their
reversed copies to make the deletion stable, using at most fourteen
centers in total.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Mirror

open Finset
open scoped Classical

variable {V : Type} {G : Mirror V} {S D C : Finset V} {n b r l q : ℕ} {u v w : V}

private theorem double_cover (hs : G.Stable S) (sub : D ⊆ S) (bad : G.Bad D)
    (size : C.card ≤ 7) (cover : ∀ w ∈ D, ∃ c ∈ C, G.Near S b c w) :
    ∃ X A : Finset V, X ⊆ S ∧ G.Stable X ∧ G.Bad X ∧ A.card ≤ 14 ∧
      ∀ w ∈ X, ∃ c ∈ A, G.Near S b c w := by
  refine ⟨D ∪ D.image G.rev, C ∪ C.image G.rev, union_subset sub ?_, ?_,
    bad.mono subset_union_left, ?_, ?_⟩
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
    exact hs v (sub hv)
  · intro w hw
    rcases mem_union.mp hw with orig | rev
    · exact mem_union_right _ (mem_image_of_mem _ orig)
    obtain ⟨v, hv, rfl⟩ := mem_image.mp rev
    rw [G.rev_rev]
    exact mem_union_left _ hv
  · exact (card_union_le _ _).trans (Nat.add_le_add size (card_image_le.trans size))
  intro w hw
  rcases mem_union.mp hw with orig | rev
  · obtain ⟨c, hc, near⟩ := cover w orig
    exact ⟨c, mem_union_left _ hc, near⟩
  obtain ⟨v, hv, rfl⟩ := mem_image.mp rev
  obtain ⟨c, hc, near⟩ := cover v hv
  exact ⟨G.rev c, mem_union_right _ (mem_image_of_mem _ hc), near.flip hs⟩

theorem removal (hs : G.Stable S) (bad : G.Bad S) (long : ¬ G.Short S (8*r+10)) :
    ∃ (b : ℕ) (D C : Finset V), D ⊆ S ∧ G.Stable D ∧ G.Bad D ∧ C.card ≤ 14 ∧
      (∀ w ∈ D, ∃ c ∈ C, G.Near S b c w) ∧ ¬ G.Short S (2*(b+2*r)+1) := by
  unfold Bad at bad
  let n := Nat.find bad
  have short : G.Short S n := Nat.find_spec bad
  have large : 8*r+10 < n := lt_of_not_ge fun le ↦ long (short.mono Subset.rfl le)
  let b := n / 4
  have enough : n ≤ 6*b := by unfold b; omega
  have small : 2*(b+2*r)+1 < n := by unfold b; omega
  obtain ⟨v, ne, k, le, walk⟩ := short
  obtain ⟨X, A, sub, _, path, size, cover⟩ := traceCover walk 6 b (le.trans enough)
  have witness : G.Bad X := ⟨k, v, ne, k, le_rfl, path⟩
  obtain ⟨D, C, ds, stable, dual, count, hit⟩ := double_cover hs sub witness size cover
  exact ⟨b, D, C, ds, stable, dual, count, hit, Nat.find_min bad small⟩

end GroupOptimization.GeneralDeltaIP.Gain.Mirror

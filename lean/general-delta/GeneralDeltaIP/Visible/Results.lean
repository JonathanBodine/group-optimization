import GeneralDeltaChallenges.BagPacking

/-!
# A common node for the central supports of a region

Several nested subtrees can have exactly the same original labels.
Choose a representative with the fewest descendant nodes. Each child
then gives a strictly smaller label set, so a central support cannot
lie entirely in a child wing.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix GroupConstrainedIP Gain Assembly

variable {N b k : ℕ} (S : SignedTree N b k) (home : Fin N → Fin b)

theorem regions_root : univ ∈ regions S home := by
  refine mem_image.mpr ⟨S.tree.root, mem_univ _, ?_⟩
  simp [below, S.tree.root_down]

private theorem representative {B : Finset (Fin N)} (hb : B ∈ regions S home) :
    ∃ u : Fin b, below S home u = B ∧
      ∀ j, S.tree.parent j = u → below S home (S.tree.child j) ⊂ B := by
  let choices := univ.filter fun u ↦ below S home u = B
  obtain ⟨v, hv, eq⟩ := mem_image.mp hb
  obtain ⟨u, hu, best⟩ := choices.exists_min_image (fun u ↦ (S.tree.down u).card)
    ⟨v, mem_filter.mpr ⟨hv, eq⟩⟩
  have h := (mem_filter.mp hu).2
  refine ⟨u, h, ?_⟩
  intro j hj
  apply ssubset_iff_subset_ne.mpr
  constructor
  · rw [← h, ← hj]
    intro i hi
    have mem := (mem_filter.mp hi).2
    rw [S.tree.child_down] at mem
    exact mem_filter.mpr ⟨mem_univ _, S.tree.subtree j mem⟩
  · intro same
    have le := best (S.tree.child j) (mem_filter.mpr ⟨mem_univ _, same⟩)
    rw [← hj] at le
    exact (S.tree.smaller j).not_ge le

theorem visible_center {B : Finset (Fin N)} (hb : B ∈ regions S home) :
    ∃ u : Fin b, below S home u = B ∧ ∀ A : Finset (Fin N),
      A.Nonempty → Central (regions S home) B A → Visible S home u A := by
  obtain ⟨u, hu, strict⟩ := representative S home hb
  refine ⟨u, hu, fun A ne central ↦ ⟨ne, ?_⟩⟩
  intro j hj
  rcases hj with hp | hc
  · have diff : S.tree.child j ≠ u := hp ▸ S.tree.distinct j
    by_contra! inside
    apply central.2 _ (mem_image_of_mem _ (mem_univ _)) (strict j hp)
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [S.tree.child_down]
    simpa [wing, diff] using inside i hi
  · obtain ⟨i, hi⟩ := ne
    have mem := central.1 hi
    rw [← hu, ← hc] at mem
    have branch := (mem_filter.mp mem).2
    rw [S.tree.child_down] at branch
    exact ⟨i, hi, by simp [wing, hc, branch]⟩

end GroupOptimization.GeneralDeltaIP.Packing

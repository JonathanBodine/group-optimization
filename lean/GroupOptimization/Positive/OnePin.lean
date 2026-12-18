module

public import GroupOptimization.Positive.Layers
import Mathlib.Tactic.Linarith

/-!
# A single pin controls a change of label

Paper I, Lemma 3.4. The proof uses the two-layer bound instead of two scans.
For a smallest bad subfamily with nonzero total label, intersect each member
with the layer covered at least twice. These intersections have nonzero labels.
The sum of their costs is at most twice the sum of the original costs, a contradiction.
The argument allows an arbitrary abelian group and needs no empty member of the family.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive

open Finset
open scoped Classical

variable {V G : Type*} [DecidableEq V] [AddCommGroup G]
variable {L : Finset (Finset V)} {c : Finset V → ℝ}

section Overlap

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {A : ι → Finset V}

/-- Inside a given set, the doubly covered layer is its overlap with all other sets. -/
theorem inter_pairLayer {i : ι} (hi : i ∈ s) :
    A i ∩ pairLayer s A = A i ∩ (s.erase i).biUnion A := by
  ext v
  rw [Finset.mem_inter, Finset.mem_inter, mem_pairLayer, Finset.mem_biUnion]
  refine and_congr_right fun hvi ↦ ⟨?_, ?_⟩
  · rintro ⟨j, hj, k, hk, hjk, hvj, hvk⟩
    by_cases hji : j = i
    · subst j
      exact ⟨k, Finset.mem_erase.mpr ⟨hjk.symm, hk⟩, hvk⟩
    exact ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩, hvj⟩
  · rintro ⟨j, hj, hvj⟩
    obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
    exact ⟨i, hi, j, hj, hji.symm, hvi, hvj⟩

/-- The total cost of the overlaps is at most twice the original sum of costs minus
twice the cost of the union. The parts outside the double layer are pairwise disjoint. -/
theorem overlap_cost (hL : UnionInterClosed L) (hc : Submodular L c) (hn : ∀ X ∈ L, 0 ≤ c X)
    (hs : 2 ≤ s.card) (hA : ∀ i ∈ s, A i ∈ L) :
    pairLayer s A ∈ L ∧
    (∑ i ∈ s, c (A i ∩ pairLayer s A)) + 2 * c (s.biUnion A) ≤ 2 * ∑ i ∈ s, c (A i) := by
  obtain ⟨hB, hcost⟩ := pairLayer_cost hL hc hn hs hA
  have hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → A i ∩ A j ⊆ pairLayer s A := by
    intro i hi j hj hij v hv
    exact mem_pairLayer.mpr ⟨i, hi, j, hj, hij, Finset.mem_inter.mp hv⟩
  have hsub : pairLayer s A ⊆ s.biUnion A := by
    intro v hv
    obtain ⟨i, hi, _, _, _, hvi, _⟩ := mem_pairLayer.mp hv
    exact Finset.mem_biUnion.mpr ⟨i, hi, hvi⟩
  have hadd := (hc.adjoin_many hL hB hA hd).2
  rw [Finset.union_eq_left.mpr hsub, Finset.sum_sub_distrib] at hadd
  exact ⟨hB, by linarith only [hadd, hcost]⟩

end Overlap

/-- A member of a smallest family with total label outside a subgroup overlaps the
other members in a set with label outside that subgroup, provided the member itself
and the union of the other members both have labels in the subgroup. -/
private theorem overlap_label (g : V → G) (K : AddSubgroup G) {s : Finset (Finset V)}
    {X : Finset V} (hX : X ∈ s) (h1 : (∑ v ∈ X, g v) ∈ K)
    (h2 : (∑ v ∈ (s.erase X).biUnion id, g v) ∈ K)
    (hne : (∑ v ∈ s.biUnion id, g v) ∉ K) :
    (∑ v ∈ X ∩ pairLayer s id, g v) ∉ K := by
  have he : X ∩ pairLayer s id = X ∩ (s.erase X).biUnion id :=
    inter_pairLayer (A := id) hX
  rw [he]
  intro h
  apply hne
  have hU : X ∪ (s.erase X).biUnion id = s.biUnion id := by
    simpa only [Finset.biUnion_insert, id_eq] using
      congrArg (fun t ↦ Finset.biUnion t id) (Finset.insert_erase hX)
  rw [← hU]
  have hsum := K.add_mem h1 h2
  rw [← Finset.sum_union_inter] at hsum
  simpa only [add_sub_cancel_right] using K.sub_mem hsum h

/-- Paper I, Lemma 3.4 in subgroup form. This lets the application use the kernel of a
character directly. Even an upper bound `D` outside the domain suffices here. -/
theorem one_pin_avoiding (hL : UnionInterClosed L) (hc : Submodular L c)
    (hn : ∀ X ∈ L, 0 ≤ c X) {D : Finset V} (hmax : ∀ X ∈ L, X ⊆ D)
    (g : V → G) (K : AddSubgroup G) (hg : (∑ v ∈ D, g v) ∉ K) :
    ∃ v ∈ D, ∀ X ∈ L, v ∈ X →
      ∃ Y ∈ L, Y ⊆ X ∧ (∑ u ∈ Y, g u) ∉ K ∧ c Y ≤ 2 * c X := by
  let Good := fun X : Finset V ↦
    ∃ Y ∈ L, Y ⊆ X ∧ (∑ u ∈ Y, g u) ∉ K ∧ c Y ≤ 2 * c X
  let B := L.filter fun X ↦ ¬ Good X
  have hbad (X) (hX : X ∈ B) : (∑ v ∈ X, g v) ∈ K := by
    obtain ⟨hXL, hnX⟩ := Finset.mem_filter.mp hX
    by_contra hx
    exact hnX ⟨X, hXL, Finset.Subset.rfl, hx, by linarith only [hn X hXL]⟩
  by_contra h
  have hcover : B.biUnion id = D := by
    apply Finset.Subset.antisymm
    · intro v hv
      obtain ⟨X, hX, hvX⟩ := Finset.mem_biUnion.mp hv
      exact hmax X (Finset.mem_filter.mp hX).1 hvX
    · intro v hv
      by_contra hmiss
      apply h
      refine ⟨v, hv, ?_⟩
      intro X hX hvX
      change Good X
      by_contra hneg
      exact hmiss (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨hX, hneg⟩, hvX⟩)
  let choices := B.powerset.filter fun s ↦ (∑ v ∈ s.biUnion id, g v) ∉ K
  have hB : B ∈ choices := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, by rwa [hcover]⟩
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image choices Finset.card ⟨B, hB⟩
  obtain ⟨hsB, hne⟩ := Finset.mem_filter.mp hs
  have hsub := Finset.mem_powerset.mp hsB
  have hmem (X) (hX : X ∈ s) : X ∈ L := (Finset.mem_filter.mp (hsub hX)).1
  have hs₀ : s.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hne
    exact hne (by simp)
  have hs₂ : 2 ≤ s.card := by
    by_contra hsmall
    have hpos := Finset.card_pos.mpr hs₀
    obtain ⟨X, rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
    rw [Finset.singleton_biUnion] at hne
    exact hne (hbad X (hsub (Finset.mem_singleton_self _)))
  obtain ⟨hC, hcost⟩ := overlap_cost (A := id) hL hc hn hs₂ hmem
  have hstrict (X) (hX : X ∈ s) : 2 * c X < c (X ∩ pairLayer s id) := by
    have hrest : (∑ v ∈ (s.erase X).biUnion id, g v) ∈ K := by
      by_contra hneg
      exact (Finset.card_erase_lt_of_mem hX).not_ge (hmin (s.erase X)
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hsub),
          hneg⟩))
    have hlabel := overlap_label g K hX (hbad X (hsub hX)) hrest hne
    apply lt_of_not_ge
    intro hle
    exact (Finset.mem_filter.mp (hsub hX)).2
      ⟨_, hL.inter (hmem X hX) hC, Finset.inter_subset_left, hlabel, hle⟩
  have hsums := Finset.sum_lt_sum_of_nonempty hs₀ hstrict
  rw [← Finset.mul_sum] at hsums
  have hU := hn _ (hL.biUnion_nonempty (A := id) hs₀ hmem)
  simp only [id_eq] at hcost
  linarith only [hsums, hU, hcost]

/-- Paper I, Lemma 3.4. Nonzero label at cost at most twice that of the input. -/
theorem one_pin (hL : UnionInterClosed L) (hc : Submodular L c)
    (hn : ∀ X ∈ L, 0 ≤ c X) {D : Finset V} (_hD : D ∈ L) (hmax : ∀ X ∈ L, X ⊆ D)
    (g : V → G) (hg : (∑ v ∈ D, g v) ≠ 0) :
    ∃ v ∈ D, ∀ X ∈ L, v ∈ X →
      ∃ Y ∈ L, Y ⊆ X ∧ (∑ u ∈ Y, g u) ≠ 0 ∧ c Y ≤ 2 * c X := by
  simpa only [AddSubgroup.mem_bot] using
    one_pin_avoiding hL hc hn hmax g ⊥ (by simpa only [AddSubgroup.mem_bot] using hg)

end GroupOptimization.Positive

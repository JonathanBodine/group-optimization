module

public import GroupOptimization.Positive.Basic
import Mathlib.Tactic.Linarith

/-!
# Two layers of a finite family

The two largest layers needed in Paper I, Section 3 are the union and the set of
elements covered at least twice. Inserting one set updates both layers by a single
intersection and two unions. The resulting submodular estimate takes the place of
sorting all the layers. Applying it to complements gives the estimate for the
penultimate layer of a family.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive

open Finset
open scoped Classical

variable {V ι : Type*} [DecidableEq V] {L : Finset (Finset V)}

/-- Submodularity on the domain only. The family need not contain the empty set. -/
def Submodular (L : Finset (Finset V)) (c : Finset V → ℝ) : Prop :=
  ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → c (X ∩ Y) + c (X ∪ Y) ≤ c X + c Y

/-- Closure under nonempty finite unions, retaining multiplicities on the index side. -/
theorem UnionInterClosed.biUnion_nonempty (hL : UnionInterClosed L) {s : Finset ι} {A : ι → Finset V}
    (hs : s.Nonempty) (hA : ∀ i ∈ s, A i ∈ L) : s.biUnion A ∈ L := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    have hiL := hA i (Finset.mem_insert_self ..)
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using hiL
    rw [Finset.biUnion_insert]
    exact hL.union hiL (ih hne fun j hj ↦ hA j (Finset.mem_insert_of_mem hj))

/-- Within a member of the family one may impose finitely many membership tests. -/
theorem UnionInterClosed.inter_all (hL : UnionInterClosed L) {T : Finset V} (hT : T ∈ L)
    (s : Finset ι) (A : ι → Finset V) (hA : ∀ i, A i ∈ L) :
    ∃ Q ∈ L, ∀ v, v ∈ Q ↔ v ∈ T ∧ ∀ i ∈ s, v ∈ A i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨T, hT, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨Q, hQ, he⟩ := ih
    refine ⟨A i ∩ Q, hL.inter (hA i) hQ, ?_⟩
    intro v
    simp [he, and_left_comm]

/-- Membership in all but at most one set is the intersection of pairwise unions.
The empty and singleton index sets give the whole ambient member `T`. -/
theorem penult_mem [Fintype ι] (hL : UnionInterClosed L) {T Q : Finset V} (hT : T ∈ L)
    {N : ι → Finset V} (hN : ∀ i, N i ∈ L)
    (hp : ∀ v, v ∈ Q ↔ v ∈ T ∧ ∀ i j, v ∉ N i → v ∉ N j → i = j) : Q ∈ L := by
  let s := (Finset.univ : Finset (ι × ι)).filter fun p ↦ p.1 ≠ p.2
  let A := fun p : ι × ι ↦ N p.1 ∪ N p.2
  obtain ⟨U, hU, hmem⟩ := hL.inter_all hT s A (fun p ↦ hL.union (hN _) (hN _))
  have he : Q = U := by
    ext v
    rw [hp, hmem]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · intro h p hps
      apply Finset.mem_union.mpr
      by_contra! hmiss
      exact (Finset.mem_filter.mp hps).2 (h _ _ hmiss.1 hmiss.2)
    · intro h i j hi hj
      by_contra hne
      have huv := h (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      exact (Finset.mem_union.mp huv).elim hi hj
  rwa [he]

section Layer

variable [DecidableEq ι]

/-- The layer of elements covered by at least two distinct indices. -/
def pairLayer (s : Finset ι) (A : ι → Finset V) : Finset V :=
  s.biUnion fun i ↦ A i ∩ (s.erase i).biUnion A

theorem mem_pairLayer {s : Finset ι} {A : ι → Finset V} {v : V} :
    v ∈ pairLayer s A ↔ ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ v ∈ A i ∧ v ∈ A j := by
  simp only [pairLayer, Finset.mem_biUnion, Finset.mem_inter, Finset.mem_erase]
  constructor
  · rintro ⟨i, hi, hvi, j, ⟨hji, hj⟩, hvj⟩
    exact ⟨i, hi, j, hj, hji.symm, hvi, hvj⟩
  · rintro ⟨i, hi, j, hj, hij, hvi, hvj⟩
    exact ⟨i, hi, hvi, j, ⟨hij.symm, hj⟩, hvj⟩

@[simp] theorem pairLayer_singleton (i : ι) (A : ι → Finset V) : pairLayer {i} A = ∅ := by
  ext v
  simp [mem_pairLayer]

theorem pairLayer_insert {i : ι} {s : Finset ι} (hi : i ∉ s) (A : ι → Finset V) :
    pairLayer (insert i s) A = pairLayer s A ∪ (A i ∩ s.biUnion A) := by
  ext v
  simp only [mem_pairLayer, Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion,
    Finset.mem_insert]
  constructor
  · rintro ⟨j, hj, k, hk, hjk, hvj, hvk⟩
    rcases hj with rfl | hj
    · exact .inr ⟨hvj, k, hk.resolve_left hjk.symm, hvk⟩
    rcases hk with rfl | hk
    · exact .inr ⟨hvk, j, hj, hvj⟩
    exact .inl ⟨j, hj, k, hk, hjk, hvj, hvk⟩
  · rintro (⟨j, hj, k, hk, hjk, hvj, hvk⟩ | ⟨hvi, j, hj, hvj⟩)
    · exact ⟨j, .inr hj, k, .inr hk, hjk, hvj, hvk⟩
    · exact ⟨i, .inl rfl, j, .inr hj, fun h ↦ hi (h ▸ hj), hvi, hvj⟩

/-- Two-layer uncrossing. A nonnegative submodular cost pays for both layers.
For two sets this is the submodular inequality itself. -/
theorem pairLayer_cost (hL : UnionInterClosed L) {c : Finset V → ℝ} (hc : Submodular L c)
    (hn : ∀ X ∈ L, 0 ≤ c X) {s : Finset ι} {A : ι → Finset V}
    (hs : 2 ≤ s.card) (hA : ∀ i ∈ s, A i ∈ L) :
    pairLayer s A ∈ L ∧ c (pairLayer s A) + c (s.biUnion A) ≤ ∑ i ∈ s, c (A i) := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hs
    have hiL := hA i (Finset.mem_insert_self ..)
    have hsL : ∀ j ∈ s, A j ∈ L := fun j hj ↦ hA j (Finset.mem_insert_of_mem hj)
    rw [pairLayer_insert hi, Finset.biUnion_insert, Finset.sum_insert hi]
    by_cases h2 : 2 ≤ s.card
    · obtain ⟨hB, hcost⟩ := ih h2 hsL
      have hU := hL.biUnion_nonempty (Finset.card_pos.mp (by omega)) hsL
      have hX := hL.inter hiL hU
      refine ⟨hL.union hB hX, ?_⟩
      linarith only [hc hiL hU, hc hB hX, hn _ (hL.inter hB hX), hcost]
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
    have hjL := hsL j (Finset.mem_singleton_self j)
    rw [pairLayer_singleton, Finset.singleton_biUnion, Finset.empty_union, Finset.sum_singleton]
    exact ⟨hL.inter hiL hjL, hc hiL hjL⟩

end Layer

/-- Adjoin sets with pairwise disjoint parts outside `W`. Nonnegativity of the
cost is unnecessary, so this estimate applies to the loss of deleting a set. -/
theorem Submodular.adjoin_many (hL : UnionInterClosed L) {c : Finset V → ℝ} (hc : Submodular L c)
    {W : Finset V} (hW : W ∈ L) {s : Finset ι} {A : ι → Finset V}
    (hA : ∀ i ∈ s, A i ∈ L) (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → A i ∩ A j ⊆ W) :
    s.biUnion A ∪ W ∈ L ∧
      c (s.biUnion A ∪ W) - c W ≤ ∑ i ∈ s, (c (A i) - c (A i ∩ W)) := by
  induction s using Finset.induction_on with
  | empty => simpa using hW
  | @insert i s hi ih =>
    have hiL := hA i (Finset.mem_insert_self ..)
    have hsub : s ⊆ insert i s := Finset.subset_insert _ _
    obtain ⟨hU, hcost⟩ := ih (fun j hj ↦ hA j (hsub hj))
      (fun j hj k hk ↦ hd j (hsub hj) k (hsub hk))
    have he : A i ∩ (s.biUnion A ∪ W) = A i ∩ W := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion]
      refine ⟨?_, fun h ↦ ⟨h.1, .inr h.2⟩⟩
      rintro ⟨hv, ⟨j, hj, hvj⟩ | hvW⟩
      · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
        exact ⟨hv, hd i (Finset.mem_insert_self ..) j (hsub hj) hij
          (Finset.mem_inter.mpr ⟨hv, hvj⟩)⟩
      · exact ⟨hv, hvW⟩
    have hstep := hc hiL hU
    rw [he] at hstep
    rw [Finset.biUnion_insert, Finset.union_assoc, Finset.sum_insert hi]
    exact ⟨hL.union hiL hU, by linarith only [hstep, hcost]⟩

end GroupOptimization.Positive

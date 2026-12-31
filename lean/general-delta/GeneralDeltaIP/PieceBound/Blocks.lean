import GeneralDeltaChallenges.PieceBound

/-! # Coarsening partitions of the pieces

Choose a partition with the fewest blocks subject to a predicate on
each block. A union of two or more of its blocks cannot satisfy that
predicate, since it would replace all of them by a single block.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.PieceBound

open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {A : Finset (Finset I)}

structure Blocks (A : Finset (Finset I)) : Prop where
  nonempty : ∀ X ∈ A, X.Nonempty
  disjoint : (A : Set (Finset I)).PairwiseDisjoint id
  cover : A.biUnion id = univ

theorem Blocks.total (h : Blocks A) {M : Type} [AddCommMonoid M] (f : I → M) :
    ∑ X ∈ A, ∑ i ∈ X, f i = ∑ i, f i := by
  rw [← h.cover, sum_biUnion h.disjoint]
  rfl

theorem Blocks.merge (h : Blocks A) {G : Finset (Finset I)} (sub : G ⊆ A) (ne : G.Nonempty) :
    Blocks (insert (G.biUnion id) (A \ G)) := by
  have away (X) (hx : X ∈ A \ G) : Disjoint (G.biUnion id) X := by
    obtain ⟨ha, hg⟩ := mem_sdiff.mp hx
    refine disjoint_left.mpr fun i hi ix ↦ ?_
    obtain ⟨Y, hy, iy⟩ := mem_biUnion.mp hi
    exact disjoint_left.mp (h.disjoint (sub hy) ha (fun eq ↦ hg (eq ▸ hy))) iy ix
  constructor
  · intro X hx
    rcases mem_insert.mp hx with rfl | hx
    · obtain ⟨Y, hy⟩ := ne
      obtain ⟨i, hi⟩ := h.nonempty Y (sub hy)
      exact ⟨i, mem_biUnion.mpr ⟨Y, hy, hi⟩⟩
    exact h.nonempty X (mem_sdiff.mp hx).1
  · intro X hx Y hy diff
    rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
    · exact (diff rfl).elim
    · exact away _ hy
    · exact (away _ hx).symm
    exact h.disjoint (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 diff
  refine eq_univ_of_forall fun i ↦ ?_
  obtain ⟨X, hx, hi⟩ := mem_biUnion.mp (show i ∈ A.biUnion id by rw [h.cover]; exact mem_univ _)
  by_cases xg : X ∈ G
  · exact mem_biUnion.mpr ⟨_, mem_insert_self .., mem_biUnion.mpr ⟨X, xg, hi⟩⟩
  exact mem_biUnion.mpr ⟨X, mem_insert_of_mem (mem_sdiff.mpr ⟨hx, xg⟩), hi⟩

theorem minimal (P : Finset I → Prop) (single : ∀ i, P {i}) :
    ∃ A : Finset (Finset I), Blocks A ∧ (∀ X ∈ A, P X) ∧
      ∀ G ⊆ A, P (G.biUnion id) → G.card ≤ 1 := by
  classical
  let good := fun A : Finset (Finset I) ↦ Blocks A ∧ ∀ X ∈ A, P X
  let S := univ.filter good
  have ne : S.Nonempty := by
    refine ⟨univ.image (fun i : I ↦ {i}), mem_filter.mpr ⟨mem_univ _, ⟨?_, ?_, ?_⟩, ?_⟩⟩
    · intro X hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact singleton_nonempty i
    · intro X hx Y hy diff
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      simpa [Function.onFun] using diff
    · exact eq_univ_of_forall fun i ↦ mem_biUnion.mpr
        ⟨{i}, mem_image_of_mem _ (mem_univ i), mem_singleton_self i⟩
    intro X hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact single i
  obtain ⟨A, ha, min⟩ := S.exists_min_image card ne
  obtain ⟨parts, ok⟩ := (mem_filter.mp ha).2
  refine ⟨A, parts, ok, fun G sub hg ↦ ?_⟩
  by_cases hn : G.Nonempty
  · have h := min (insert (G.biUnion id) (A \ G)) (mem_filter.mpr
      ⟨mem_univ _, parts.merge sub hn, fun X hx ↦ (mem_insert.mp hx).elim
        (fun eq ↦ eq.symm ▸ hg) (fun h ↦ ok _ (mem_sdiff.mp h).1)⟩)
    have le := h.trans (card_insert_le _ _)
    rw [card_sdiff_of_subset sub] at le
    have := card_le_card sub
    omega
  simp [not_nonempty_iff_eq_empty.mp hn]

end GroupOptimization.GeneralDeltaIP.Flow.PieceBound

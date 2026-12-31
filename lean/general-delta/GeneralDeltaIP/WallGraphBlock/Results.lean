import GeneralDeltaChallenges.WallGraphBlock
import GeneralDeltaIP.WallGraphSector.Results
import GroupOptimization.Digraph.Menger

/-! # Vertex-disjoint paths from blocks

One artificial source represents each block. Its outgoing arcs remember the
existence of a first edge. Disjointness of the blocks allows us to choose
the physical starting vertices after obtaining a linkage.
-/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open DirectedPaths Finset
open scoped Classical

namespace BlockPaths

variable {M V I : Type}

def network (a b : M → V) (S : I → Set V) (A T : Set V) : Digraph (I ⊕ V) where
  Adj
    | .inl i, .inr v => v ∈ A ∪ T ∧ ∃ x ∈ S i, Adj a b Set.univ x v
    | .inr u, .inr v => u ∈ A ∧ v ∈ A ∪ T ∧ Adj a b Set.univ u v
    | _, .inl _ => False

def terminal (T : Set V) : I ⊕ V → Prop
  | .inl _ => False
  | .inr v => v ∈ T

variable {a b : M → V} {S : I → Set V} {A T : Set V}

theorem tail (l : List (I ⊕ V)) (u : V)
    (chain : (Sum.inr u :: l).IsChain (network a b S A T).Adj)
    (dest : terminal T ((Sum.inr u :: l).getLast (by simp))) :
    ∃ y ∈ T, ∃ R : Set V, u ∈ R ∧ y ∈ R ∧ Tied a b Set.univ R ∧ R ⊆ insert y A ∧
      ∀ v ∈ R, Sum.inr v ∈ Sum.inr u :: l := by
  induction l generalizing u with
  | nil =>
    refine ⟨u, dest, {u}, rfl, rfl, ?_, Set.singleton_subset_iff.mpr (Set.mem_insert _ _), ?_⟩
    · intro w _ i hi j hj
      rw [Set.mem_singleton_iff.mp hi, Set.mem_singleton_iff.mp hj]
    rintro _ rfl
    exact List.mem_cons_self
  | cons z l ih =>
    obtain ⟨step, rest⟩ := List.isChain_cons_cons.mp chain
    cases z with
    | inl _ => exact False.elim step
    | inr v =>
      change u ∈ A ∧ v ∈ A ∪ T ∧ Adj a b Set.univ u v at step
      obtain ⟨y, yt, R, vr, yr, tied, sub, used⟩ := ih v rest dest
      refine ⟨y, yt, insert u R, Set.mem_insert _ _, .inr yr, tied.adjoin vr step.2.2.flip,
        Set.insert_subset (.inr step.1) sub, ?_⟩
      rintro t (rfl | mem)
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (used t mem)

theorem arm {i : I} (P : DirPath (network a b S A T))
    (start : P.start = Sum.inl i) (dest : terminal T P.finish) :
    ∃ x y R, ReachArm a b (S i) A T x y R ∧
      ∀ v ∈ R, v ∈ S i ∨ (v ∈ A ∪ T ∧ Sum.inr v ∈ P.verts) := by
  rcases P with ⟨⟨_ | ⟨z,l⟩, ne, chain⟩, _⟩
  · exact (ne rfl).elim
  change z = Sum.inl i at start
  subst z
  cases l with
  | nil => exact False.elim dest
  | cons z l =>
    obtain ⟨step, rest⟩ := List.isChain_cons_cons.mp chain
    cases z with
    | inl _ => exact False.elim step
    | inr u =>
      change u ∈ A ∪ T ∧ ∃ x ∈ S i, Adj a b Set.univ x u at step
      obtain ⟨x, xs, edge⟩ := step.2
      obtain ⟨y, yt, R, ur, yr, tied, sub, used⟩ := tail l u rest dest
      refine ⟨x, y, insert x R, ⟨xs, yt, Set.mem_insert _ _, .inr yr,
        tied.adjoin ur edge.flip, Set.insert_subset (Set.mem_insert _ _)
          (sub.trans (Set.subset_insert _ _))⟩, ?_⟩
      rintro v (rfl | mem)
      · exact .inl xs
      refine .inr ⟨?_, List.mem_cons_of_mem _ (used v mem)⟩
      rcases sub mem with rfl | ha
      · exact .inr yt
      exact .inl ha

variable [Fintype V] [Fintype I]

theorem linked (apart : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (away : ∀ i, Disjoint (S i) (A ∪ T))
    (L : Linkage (network a b S A T) (Fintype.card I))
    (start : L.starts ⊆ (Set.range Sum.inl).toFinset)
    (stop : L.ends ⊆ {z | terminal T z}.toFinset) : FromBlocks a b S A T := by
  have size : (Set.range (Sum.inl : I → I ⊕ V)).toFinset.card = Fintype.card I := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset, Set.ncard_range_of_injective Sum.inl_injective,
      Nat.card_eq_fintype_card]
  have all := eq_of_subset_of_card_le start (size.trans L.card_starts.symm).le
  have pick (i : I) : ∃ j, (L.paths j).start = Sum.inl i := by
    have hi : Sum.inl i ∈ L.starts := all.symm ▸ Set.mem_toFinset.mpr (Set.mem_range_self i)
    obtain ⟨j, _, eq⟩ := mem_image.mp hi
    exact ⟨j, eq⟩
  choose f hf using pick
  have sink (i : I) : terminal T (L.paths (f i)).finish :=
    Set.mem_toFinset.mp (stop (mem_image_of_mem _ (mem_univ (f i))))
  choose x y R arms mem using fun i ↦ arm (L.paths (f i)) (hf i) (sink i)
  refine ⟨x, y, R, arms, fun i j ne ↦ Set.disjoint_left.mpr ?_⟩
  intro v vi vj
  rcases mem i v vi with s | ⟨p, u⟩ <;> rcases mem j v vj with t | ⟨q, w⟩
  · exact Set.disjoint_left.mp (apart ne) s t
  · exact Set.disjoint_left.mp (away i) s q
  · exact Set.disjoint_left.mp (away j) t p
  have diff : f i ≠ f j := fun eq ↦ ne (Sum.inl.inj ((hf i).symm.trans (eq.symm ▸ hf j)))
  exact L.disjoint diff u w

end BlockPaths

open BlockPaths

theorem blockMenger : BlockMenger := by
  intro M V I _ _ a b S A T apart away dis
  let sources := (Set.range (Sum.inl : I → I ⊕ V)).toFinset
  let sinks := {z : I ⊕ V | terminal T z}.toFinset
  rcases linkage_or_barrier (network a b S A T) sources sinks (Fintype.card I) with
    ⟨L, start, stop⟩ | ⟨P, C, start, stop, _, step, small⟩
  · exact .inl (linked apart away L start stop)
  right
  have live : ∃ i : I, Sum.inl i ∈ P := by
    by_contra! none
    have sub : Set.range (Sum.inl : I → I ⊕ V) ⊆ (↑(C \ P) : Set (I ⊕ V)) := by
      rintro _ ⟨i, rfl⟩
      exact mem_sdiff.mpr ⟨start (Set.mem_toFinset.mpr (Set.mem_range_self i)), none i⟩
    have le := Set.ncard_le_ncard sub
    rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card,
      Set.ncard_coe_finset] at le
    exact small.not_ge le
  obtain ⟨i, hi⟩ := live
  let D := {v ∈ A ∪ T | Sum.inr v ∈ C \ P}
  let K := S i ∪ {v ∈ A | Sum.inr v ∈ P}
  refine ⟨i, D, K, fun _ h ↦ h.1, ?_, Set.subset_union_left, ?_, ?_⟩
  · have sub : (Sum.inr : V → I ⊕ V) '' D ⊆ (↑(C \ P) : Set (I ⊕ V)) := by
      rintro _ ⟨v, h, rfl⟩
      exact h.2
    have le := Set.ncard_le_ncard sub
    rw [Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset] at le
    exact le.trans_lt small
  · refine Set.disjoint_left.mpr ?_
    rintro v (hs | ⟨ha, _⟩) ht
    · exact Set.disjoint_left.mp (away i) hs (.inr ht)
    exact Set.disjoint_left.mp dis ha ht
  rintro u hu v ⟨hv, clear⟩ edge
  have reach : Sum.inr v ∈ C := by
    rcases hu with hs | ⟨ha, hp⟩
    · exact step _ hi (.inr v) ⟨hv, u, hs, edge⟩
    exact step _ hp (.inr v) ⟨ha, hv, edge⟩
  have inside : Sum.inr v ∈ P := by_contra fun h ↦ clear ⟨hv, mem_sdiff.mpr ⟨reach, h⟩⟩
  refine .inr ⟨?_, inside⟩
  exact hv.resolve_right fun ht ↦ disjoint_left.mp stop inside (Set.mem_toFinset.mpr ht)

end GroupOptimization.GeneralDeltaIP.WallGraph

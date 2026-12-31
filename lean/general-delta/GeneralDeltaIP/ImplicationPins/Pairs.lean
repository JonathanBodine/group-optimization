import GeneralDeltaChallenges.Implications
import GroupOptimization.CongruencySubmodular.PositiveTransversal

/-! # Removing overlap in a maximum pair of motions -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Motion

open Finset
open scoped Classical

variable {V : Type} {R : Rules V} {P N Q M : Finset V}

theorem forward.union (p : forward R P) (q : forward R Q) : forward R (P ∪ Q) := by
  refine ⟨union_subset p.1 q.1, fun i j e h ↦ ?_⟩
  exact mem_union.mpr ((mem_union.mp h).imp (p.2 i j e) (q.2 i j e))

theorem forward.inter (p : forward R P) (q : forward R Q) : forward R (P ∩ Q) := by
  refine ⟨inter_subset_left.trans p.1, fun i j e h ↦ ?_⟩
  exact mem_inter.mpr ((mem_inter.mp h).imp (p.2 i j e) (q.2 i j e))

theorem pair.union (p : pair R P N) (q : pair R Q M) : pair R (P ∪ Q) (N ∪ M) := by
  refine ⟨p.1.union q.1, ⟨union_subset p.2.1.1 q.2.1.1, ?_⟩, ?_⟩
  · exact fun i j e h ↦ mem_union.mpr ((mem_union.mp h).imp (p.2.1.2 i j e) (q.2.1.2 i j e))
  · exact fun i j e h ↦ mem_union.mpr ((mem_union.mp h).imp (p.2.2 i j e) (q.2.2 i j e))

theorem backward.inter (p : backward R N) (q : backward R M) : backward R (N ∩ M) := by
  refine ⟨inter_subset_left.trans p.1, fun i j e h ↦ ?_⟩
  exact mem_inter.mpr ((mem_inter.mp h).imp (p.2 i j e) (q.2 i j e))

theorem pair.reduce (p : pair R P N) : pair R (P \ N) (N \ P) := by
  refine ⟨⟨sdiff_subset.trans p.1.1, ?_⟩, ⟨sdiff_subset.trans p.2.1.1, ?_⟩, ?_⟩
  · intro i j e hi
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨p.1.2 i j e hp, fun h ↦ hn (p.2.1.2 i j e h)⟩
  · intro i j e hj
    obtain ⟨hn, hp⟩ := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨p.2.1.2 i j e hn, fun h ↦ hp (p.1.2 i j e h)⟩
  · intro i j e hi
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨p.2.2 i j e hp, fun h ↦ hn (p.2.2 j i (R.symm e) h)⟩

theorem maximum_pair [Fintype V] (R : Rules V) (a : V → ℤ) :
    ∃ Q M, pair R Q M ∧ Disjoint Q M ∧ ∀ P N, pair R P N →
      (∑ i ∈ P, a i) - (∑ i ∈ N, a i) ≤ (∑ i ∈ Q, a i) - (∑ i ∈ M, a i) := by
  let L := univ.filter fun e : Finset V × Finset V ↦ pair R e.1 e.2
  have empty : pair R ∅ ∅ := by simp [pair, forward, backward]
  have ne : L.Nonempty := ⟨(∅, ∅), mem_filter.mpr ⟨mem_univ _, empty⟩⟩
  obtain ⟨⟨Q,M⟩, mem, opt⟩ := L.exists_max_image
    (fun e ↦ (∑ i ∈ e.1, a i) - (∑ i ∈ e.2, a i)) ne
  have h : pair R Q M := (mem_filter.mp mem).2
  refine ⟨_, _, h.reduce, disjoint_left.mpr fun _ hi hj ↦
    (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1, ?_⟩
  intro P N ok
  refine (opt (P,N) (mem_filter.mpr ⟨mem_univ _, ok⟩)).trans ?_
  have split (U W : Finset V) :
      (∑ i ∈ U \ W, a i) + (∑ i ∈ U ∩ W, a i) = ∑ i ∈ U, a i := by
    have sep : Disjoint (U \ W) (U ∩ W) := disjoint_left.mpr fun _ hu hw ↦
      (mem_sdiff.mp hu).2 (mem_inter.mp hw).2
    have eq : U \ W ∪ U ∩ W = U := by simp
    rw [← sum_union sep, eq]
  have left := split Q M
  have right := split M Q
  rw [inter_comm M Q] at right
  dsimp
  omega

end GroupOptimization.GeneralDeltaIP.Stable.Motion

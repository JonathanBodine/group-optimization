import GeneralDeltaChallenges.EnvelopeTags

namespace GroupOptimization.GeneralDeltaIP.Envelope

open Finset Module Subdivision BinaryCode
open scoped Classical

theorem sliceLoad : SliceLoad := by
  intro m n a c S h good j
  let atV (v : Fin m) := univ.filter (fun i ↦ h i v ≠ 0)
  have one (v) : (atV v).card ≤ 1 := by
    exact card_le_one.mpr fun i hi k hk ↦
      good.unique v i k (mem_filter.mp hi).2 (mem_filter.mp hk).2
  have sub : univ.filter (fun i ↦ diff (ZMod 2) a c (h i) j ≠ 0) ⊆
      atV (a j) ∪ atV (c j) := by
    intro i hi
    by_contra off
    simp only [mem_union,atV,mem_filter,mem_univ,true_and,not_or,ne_eq,not_not] at off
    exact (mem_filter.mp hi).2 (by simp [diff,off.1,off.2])
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (one _) (one _)))

private theorem sliced {m : ℕ} {S : Finset (Fin m)} (u : ↥S → Fin m → ZMod 2)
    (id : ∀ i j : ↥S, u i j = point i.val j.val) : Slices S (slice u) := by
  have unique (i j : ↥S) (eq : ∀ k : ↥S, point k.val i.val = point k.val j.val) :
      i = j := by
    by_contra ne
    have h := eq j
    simp [point,show i.val ≠ j.val from fun e ↦ ne (Subtype.ext e)] at h
  constructor
  · intro i j
    by_cases e : i = j
    · subst j
      simp [slice,id,point]
    have ne : ¬ ∀ k : ↥S, u k j = point k.val i.val :=
      fun eq ↦ e (unique i j fun k ↦ (eq k).symm.trans (id k j))
    rw [slice,ite_eq_right ne,point,
      ite_eq_right (show j.val ≠ i.val from fun h ↦ e (Subtype.ext h.symm))]
  · intro v i j hi hj
    simp only [slice,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not] at hi hj
    exact unique i j fun k ↦ (hi k).symm.trans (hj k)

theorem sparseSlices_of (tags : SparseTags) : SparseSlices := by
  intro m r a c S
  obtain ⟨L,u,size,id,support⟩ := tags (diff (ZMod 2) a c) S
  have good := sliced u id
  refine ⟨slice u,good,?_⟩
  let D := fun i ↦ diff (ZMod 2) a c (slice u i)
  have sub (i) : nz (D i) ⊆ L := by
    intro e he
    by_contra off
    have eq (k) : u k (c e) = u k (a e) := by
      apply sub_eq_zero.mp
      by_contra ne
      exact off (support k (mem_filter.mpr ⟨mem_univ _,ne⟩))
    apply (mem_filter.mp he).2
    change slice u i (c e) - slice u i (a e) = 0
    simp [slice,eq]
  have count (i) : (nz (D i)).card = ∑ e ∈ L, if D i e ≠ 0 then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    congr 1
    exact Finset.ext fun e ↦ ⟨fun he ↦ mem_filter.mpr ⟨sub i he,(mem_filter.mp he).2⟩,
      fun he ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩⟩
  have bound : (∑ i, (nz (D i)).card) ≤ 2 * L.card := by
    simp_rw [count]
    rw [sum_comm]
    calc
      _ ≤ ∑ _e ∈ L, 2 := by
        refine sum_le_sum fun e _ ↦ ?_
        rw [sum_boole,Nat.cast_id]
        exact sliceLoad a c S _ good e
      _ = _ := by simp [Nat.mul_comm]
  unfold tension
  exact (Nat.add_le_add_right bound _).trans (by omega)

end GroupOptimization.GeneralDeltaIP.Envelope

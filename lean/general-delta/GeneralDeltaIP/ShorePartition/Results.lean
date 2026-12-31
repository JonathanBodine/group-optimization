import GeneralDeltaChallenges.ShorePieces
import GeneralDeltaIP.ShoreComponent.Results
import GeneralDeltaIP.ShoreColumns.Results

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset DisplayTree
open scoped Classical

variable {n : ℕ}

private theorem least_member (Q : Rational n) (j : Fin n) :
    ∃ m, same Q m j ∧ ∀ b, same Q m b → m ≤ b := by
  have live : (groupOf Q j).Nonempty :=
    ⟨j,mem_filter.mpr ⟨mem_univ _,fun _ _ ↦ Iff.rfl⟩⟩
  have hm : same Q j ((groupOf Q j).min' live) :=
    (mem_filter.mp (min'_mem _ live)).2
  refine ⟨_,fun X h ↦ (hm X h).symm,fun b hb ↦ min'_le _ b ?_⟩
  exact mem_filter.mpr ⟨mem_univ _,fun X h ↦ (hm X h).trans (hb X h)⟩

private theorem empty_piece (Q : Rational n) : subpiece Q ∅ := by
  constructor
  · intro z _
    simp
    exact Q.zero_mem
  intro X _
  exact .inl (Set.eq_empty_of_forall_notMem fun i ↦ by
    have := i.isLt
    simp at this)

theorem partitionRefined : PartitionRefined := by
  intro n S T L part refineT
  constructor
  · intro x
    obtain ⟨i,hx,_⟩ := part x
    obtain ⟨j,rfl⟩ := label_surj S i x hx
    let Q := segment L (S i) true
    obtain ⟨m,hm,least⟩ := least_member Q j
    refine ⟨label S i m,?_,?_⟩
    · change label S i j ∈ T (label S i m)
      rw [refineT i m,ite_eq_left least]
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hm⟩)
    intro y hy
    obtain ⟨k,hk,_⟩ := part y
    obtain ⟨c,rfl⟩ := label_surj S k y hk
    rw [refineT k c] at hy
    split at hy
    · rename_i first
      obtain ⟨b,hb,eq⟩ := mem_image.mp hy
      have ki : k = i := (part (label S i j)).unique (eq ▸ label_mem S k b) hx
      subst k
      have bj : b = j := ((S i).orderEmbOfFin rfl).injective eq
      subst b
      have hc : same Q c j := (mem_filter.mp hb).2
      have cm : same Q c m := fun X h ↦ (hc X h).trans (hm X h).symm
      exact congrArg (label S i) (le_antisymm (first m cm)
        (least c fun X h ↦ (cm X h).symm))
    simp at hy
  intro k
  obtain ⟨i,hi,_⟩ := part k
  obtain ⟨j,rfl⟩ := label_surj S i k hi
  refine ⟨i,?_⟩
  rw [refineT i j]
  split
  · exact ⟨_,rfl,component _ j⟩
  exact ⟨∅,by simp,empty_piece _⟩

end GroupOptimization.GeneralDeltaIP.Shore

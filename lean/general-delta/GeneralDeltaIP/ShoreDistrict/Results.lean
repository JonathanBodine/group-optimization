import GeneralDeltaChallenges.ShoreDistrict
import GeneralDeltaIP.BagPacking.Local
import GeneralDeltaIP.PortTree.Wings

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset GroupConstrainedIP Assembly Packing DisplayTree
open scoped Classical

variable {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}

private theorem on_shore (H : Hub S) {e : Fin k} (he : S.incident H.u e)
    {i : Fin n} (hi : i ∈ shore S home H.u e) :
    region S home H.u i = ↑(shore S home H.u e) := by
  have w := (mem_filter.mp hi).2
  have off : home i ≠ H.u := fun h ↦ H.no_center he (h ▸ w)
  ext j
  constructor
  · rintro (⟨f,hf,mem,hj⟩|rfl)
    · have fe := (H.unique off).unique ⟨hf,(mem_filter.mp mem).2⟩ ⟨he,w⟩
      subst f
      exact hj
    exact hi
  exact fun hj ↦ .inl ⟨e,he,hi,hj⟩

private theorem at_node (H : Hub S) (home : Fin n → Fin b) (i : Fin n) :
    (home i = H.u ∧ region S home H.u i = {i}) ∨
    ∃ e, S.incident H.u e ∧ region S home H.u i = ↑(shore S home H.u e) := by
  by_cases h : home i = H.u
  · refine .inl ⟨h,Set.Subset.antisymm ?_ Set.subset_union_right⟩
    rintro j (⟨e,he,hi,_⟩|hj)
    · exact (H.no_center he (h ▸ (mem_filter.mp hi).2)).elim
    exact hj
  obtain ⟨e,⟨he,w⟩,_⟩ := H.unique h
  exact .inr ⟨e,he,on_shore H he (mem_filter.mpr ⟨mem_univ _,w⟩)⟩

theorem districts : Districts := by
  intro n b k S home u valid
  obtain ⟨owner,own⟩ := exists_home valid
  let H : Hub S := ⟨u,owner,∅,∅,valid,own,by simp⟩
  let R := region S home u
  have self (i) : i ∈ R i := .inr rfl
  have eq {i j} (mem : j ∈ R i) : R j = R i := by
    rcases at_node H home i with ⟨_,h⟩|⟨e,he,h⟩
    · have ji : j = i := h.le mem
      rw [ji]
    exact (on_shore H he (h.le mem)).trans h.symm
  constructor
  · intro i
    let C := univ.filter (· ∈ R i)
    have live : C.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,self i⟩⟩
    let m := C.min' live
    have hm : m ∈ R i := (mem_filter.mp (C.min'_mem live)).2
    have least (j) (hj : j ∈ R i) : m ≤ j :=
      C.min'_le j (mem_filter.mpr ⟨mem_univ _,hj⟩)
    refine ⟨m,?_,?_⟩
    · change i ∈ if ∀ j ∈ R m, m ≤ j then univ.filter (· ∈ R m) else ∅
      rw [eq hm,ite_eq_left least]
      exact mem_filter.mpr ⟨mem_univ _,self i⟩
    intro j hj
    change i ∈ if ∀ x ∈ R j, j ≤ x then univ.filter (· ∈ R j) else ∅ at hj
    split at hj
    · rename_i first
      have same := eq (mem_filter.mp hj).2
      exact le_antisymm (first m (same.le hm)) (least j (same.ge (self j)))
    simp at hj
  intro i
  unfold district
  split
  · right
    rcases at_node H home i with ⟨c,h⟩|⟨e,he,h⟩
    · left
      refine ⟨c,?_⟩
      change region S home u i = {i} at h
      ext j
      simp [h]
    right
    refine ⟨e,he,?_⟩
    change region S home u i = ↑(shore S home u e) at h
    ext j
    simp [h]
  exact .inl rfl

end GroupOptimization.GeneralDeltaIP.Shore

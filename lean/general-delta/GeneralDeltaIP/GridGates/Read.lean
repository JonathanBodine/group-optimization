import GeneralDeltaChallenges.GridGates
import GeneralDeltaIP.GridLast.Results

/-! # Evaluating a mask on the retained positions

A mask singling out one retained position reads its bit. Its complement
does too, since the sum over the circuit vanishes.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid.Gates

open Relations Finset
open scoped Classical

variable {E : Type} [Fintype E] {C K S : Set E} {i j : E} {x : Bits E}

theorem restrict (sub : K ⊆ C) (zero : ∀ i ∈ C \ K, x i = 0) :
    response x C = response x K := by
  have h := Last.restrict x zero
  rwa [Set.inter_eq_right.mpr sub,eq_comm] at h

theorem one (allow : Allows C K x) (sub : S ⊆ C) (mem : i ∈ S)
    (only : ∀ j ∈ K, i ≠ j → j ∉ S) : response x S = x i := by
  have zero : ∀ j ∈ S \ {i}, x j = 0 := by
    rintro j ⟨js,ne⟩
    exact allow.2 j ⟨sub js,fun hit ↦ only j hit (Ne.symm ne) js⟩
  rw [restrict (Set.singleton_subset_iff.mpr mem) zero]
  unfold response
  trans ∑ e ∈ ({i} : Finset E), x e
  · apply sum_congr _ (fun _ _ ↦ rfl)
    ext
    simp
  rw [sum_singleton]

theorem read (allow : Allows C K x) (sub : S ⊆ C) (hi : i ∈ C)
    (diff : ∀ j ∈ K, i ≠ j → (i ∈ S ↔ j ∉ S)) : response x S = x i := by
  by_cases hit : i ∈ S
  · exact one allow sub hit fun j hj ne ↦ (diff j hj ne).mp hit
  have other : response x (C \ S) = x i := by
    refine one allow Set.sdiff_subset ⟨hi,hit⟩ ?_
    exact fun j hj ne m ↦ hit ((diff j hj ne).mpr m.2)
  have total := allow.1
  rw [Last.decompose x C S,Set.inter_eq_right.mpr sub,other] at total
  exact (by decide : ∀ a b : ZMod 2, a+b = 0 → a = b) _ _ total

theorem pair_read (allow : Allows C {i,j} x) (sub : S ⊆ C) (hi : i ∈ C)
    (diff : i ∈ S ↔ j ∉ S) : response x S = x i := by
  apply read allow sub hi
  rintro k (rfl|mem) ne
  · exact (ne rfl).elim
  exact (show k = j from mem).symm ▸ diff

omit [Fintype E] in
theorem pair_inside (hi : i ∈ C) (hj : j ∈ C) : ({i,j} : Set E) ⊆ C :=
  Set.insert_subset hi (Set.singleton_subset_iff.mpr hj)

theorem realize_pair (hi : i ∈ C) (hj : j ∈ C) (ne : i ≠ j) (b : ZMod 2) :
    ∃ x : Bits E, Allows C {i,j} x ∧ x i = b := by
  let x := ({i,j} : Set E).indicator (fun _ ↦ b)
  have off : ∀ k ∈ C \ {i,j}, x k = 0 := fun _ m ↦ Set.indicator_of_notMem m.2 _
  have xi : x i = b := Set.indicator_of_mem (Set.mem_insert _ _) _
  have xj : x j = b := Set.indicator_of_mem (by simp) _
  refine ⟨x,⟨?_,off⟩,xi⟩
  rw [restrict (pair_inside hi hj) off]
  unfold response
  trans ∑ e ∈ ({i,j} : Finset E), x e
  · apply sum_congr _ (fun _ _ ↦ rfl)
    ext
    simp
  rw [sum_pair ne,xi,xj]
  exact (by decide : ∀ a : ZMod 2, a+a = 0) b

end GroupOptimization.GeneralDeltaIP.Grid.Gates

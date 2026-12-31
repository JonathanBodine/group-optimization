import GeneralDeltaIP.ReservedLabels.Results

/-! # Correcting a sum through disjoint layers

Hold all but one choice in a layer at their reference values. Their
contribution cancels in the difference of two layer sums. Apply the
reserved-label theorem to the layer sums and expand the chosen sum
over the union, restoring the reference values outside it.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.Reserve

open Finset
open scoped Pointwise

variable {G I : Type} [AddCommGroup G] [DecidableEq I]

def generated (T : Set G) : AddSubgroup G :=
  AddSubgroup.closure {x | ∃ u ∈ T, ∃ v ∈ T, x = u - v}

theorem generated_sum (A : I → Set G) (a : I → G) (S : Finset I)
    (ha : ∀ i ∈ S, a i ∈ A i) {j : I} (hj : j ∈ S) :
    generated (A j) ≤ generated (∑ i ∈ S, A i) := by
  have rest : (∑ i ∈ S.erase j, a i) ∈ ∑ i ∈ S.erase j, A i :=
    (Set.mem_finsetSum _ _ _).mpr ⟨a, fun {i} hi ↦ ha i (mem_of_mem_erase hi), rfl⟩
  rw [← add_sum_erase _ A hj]
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨u, hu, v, hv, rfl⟩
  exact AddSubgroup.subset_closure
    ⟨_, Set.add_mem_add hu rest, _, Set.add_mem_add hv rest, (add_sub_add_right_eq_sub ..).symm⟩

variable [Fintype G] [Fintype I]

theorem correct_layers (L : Fin (Fintype.card G) → Finset I)
    (pw : Pairwise (fun i j ↦ Disjoint (L i) (L j)))
    (H : AddSubgroup G) (A : I → Set G) (a : I → G)
    (ha : ∀ i ∈ univ.biUnion L, a i ∈ A i)
    (gen : ∀ j, H ≤ generated (∑ i ∈ L j, A i)) (d : G) (hd : d ∈ H) :
    ∃ f : I → G, (∀ i ∈ univ.biUnion L, f i ∈ A i) ∧
      (∀ i, i ∉ univ.biUnion L → f i = a i) ∧ ∑ i, f i = ∑ i, a i + d := by
  have ref (j) : (∑ i ∈ L j, a i) ∈ ∑ i ∈ L j, A i :=
    (Set.mem_finsetSum _ _ _).mpr ⟨a, fun {i} hi ↦ ha i
      (mem_biUnion.mpr ⟨j, mem_univ _, hi⟩), rfl⟩
  obtain ⟨s, hs, eq⟩ := Gain.reservedLabels H (fun j ↦ ∑ i ∈ L j, A i)
    (fun j ↦ ∑ i ∈ L j, a i) ref gen (by simp) d hd
  let R := univ.biUnion L
  have disj : Set.PairwiseDisjoint (↑(univ : Finset (Fin (Fintype.card G)))) L :=
    fun _ _ _ _ ne ↦ pw ne
  have reach : (∑ i ∈ R, a i) + d ∈ ∑ i ∈ R, A i := by
    unfold R
    rw [sum_biUnion disj, sum_biUnion disj, ← eq]
    exact (Set.mem_fintype_sum _ _).mpr ⟨s, hs, rfl⟩
  obtain ⟨g, hg, total⟩ := (Set.mem_finsetSum R A _).mp reach
  refine ⟨R.piecewise g a, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · rw [piecewise_eq_of_mem _ _ _ hi]
    exact hg hi
  · exact piecewise_eq_of_notMem _ _ _ hi
  rw [← sum_add_sum_compl R, ← sum_add_sum_compl R a]
  rw [sum_congr rfl (fun _ hi ↦ piecewise_eq_of_mem R g a hi),
    sum_congr rfl (fun _ hi ↦ piecewise_eq_of_notMem R g a (mem_compl.mp hi)), total]
  abel

end GroupOptimization.GeneralDeltaIP.Packing.Reserve

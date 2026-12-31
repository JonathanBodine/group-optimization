import GeneralDeltaIP.GraphPorts.Cycle
import GeneralDeltaIP.LiveFlow.Results

/-! # Disjoint live sets give an integral packing

Select a cycle in each live set. A signed position appears on at most
one selected cycle. The resulting total at each trace position, after
correction by free transfers, is a difference of two indicators.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.GraphPorts

open Finset Assembly StarRefinement Signed
open scoped Classical

variable {I : Type} {a n v K : ℕ} {D : Ports I a n} {G : Graph v a}
  {P : (Fin n → ℝ) → Prop}

private theorem record_tiny {m : ℕ} {S : Fin m → Finset (Token I)}
    (pw : Pairwise fun j k ↦ Disjoint (S j) (S k)) (i : I) :
    Tiny (∑ j, record (S j) i) := by
  have disj : Set.PairwiseDisjoint (↑(univ : Finset (Fin m))) S :=
    fun _ _ _ _ ne ↦ pw ne
  intro p
  unfold record
  rw [sum_sub_distrib, ← sum_biUnion disj, ← sum_biUnion disj,
    Pi.sub_apply, Finset.sum_apply, Finset.sum_apply]
  simp only [mark, sum_ite_eq']
  split_ifs <;> norm_num

variable [Fintype I]

theorem graph_limit (h : D.Valid (.graphic v G) K P) :
    Limit (Live (graph D (ends D G))) K := by
  intro m sets live pw
  have pick (j) : ∃ S ⊆ sets j, ∃ z, D.Feasible (.graphic v G) z ∧
      ∀ i, D.Free i (record S i - D.read z i) := by
    obtain ⟨S, sub, ne, f, perm, edge⟩ := permuting_successors (live j)
    exact ⟨S, sub, cycle_vector h ne f perm edge⟩
  choose S sub z feasible free using pick
  have disj : Pairwise fun j k ↦ Disjoint (S j) (S k) :=
    fun j k ne ↦ (pw ne).mono (sub j) (sub k)
  apply h.limit m z feasible
  intro i
  have fr := free_sum h i univ (fun j ↦ record (S j) i - D.read (z j) i)
    (fun j _ ↦ free j i)
  rw [sum_sub_distrib] at fr
  refine ⟨_, fr, ?_⟩
  rw [add_sub_cancel]
  exact record_tiny disj i

end GroupOptimization.GeneralDeltaIP.Packing.GraphPorts

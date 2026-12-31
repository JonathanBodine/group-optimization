import GeneralDeltaChallenges.DirectedPacking

/-! # Deleting vertices and extending disjoint packings

These estimates apply to arbitrary finite sets. A set removed by a
vertex deletion contributes its weight to the load at some deleted
vertex. A packing that avoids a specified member of the family can
be extended by that member.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset

/-- Restricting the index set of nonnegative weights preserves the load bound. -/
theorem Load.restrict {V ι : Type} [DecidableEq V] [Fintype ι]
    {f : ι → Finset V} {w : ι → ℝ} {u : ℝ} (load : Load f w u)
    (nn : ∀ i, 0 ≤ w i) (A : Finset ι) :
    Load (fun i : A ↦ f i) (fun i : A ↦ w i) u := by
  intro v
  let cost := fun i ↦ if v ∈ f i then w i else 0
  change (∑ i ∈ A.attach, cost i.val) ≤ u
  rw [sum_attach]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ A) ?_).trans (load v)
  intro i _ _
  unfold cost
  split
  · exact nn i
  · exact le_rfl

/-- The mass lost upon deleting X is at most the total load on X. -/
theorem Load.deletion {V ι : Type} [DecidableEq V] [Fintype ι]
    {f : ι → Finset V} {w : ι → ℝ} {u : ℝ} (load : Load f w u)
    (nn : ∀ i, 0 ≤ w i) (X : Finset V) :
    (∑ i, w i) ≤ (∑ i ∈ univ.filter (fun i ↦ Disjoint (f i) X), w i) + X.card * u := by
  let cost := fun i v ↦ if v ∈ f i then w i else 0
  have pos (i v) : 0 ≤ cost i v := by
    unfold cost
    split
    · exact nn i
    · exact le_rfl
  have total : (∑ i, ∑ v ∈ X, cost i v) ≤ X.card * u := by
    rw [sum_comm]
    exact (sum_le_sum (s := X) (fun v _ ↦ load v)).trans_eq (by simp)
  refine le_trans ?_ (add_le_add le_rfl total)
  rw [sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split
  · exact le_add_of_nonneg_right (sum_nonneg fun v _ ↦ pos i v)
  · rename_i h
    obtain ⟨v, hv, hx⟩ := not_disjoint_iff.mp h
    rw [zero_add]
    have le := single_le_sum (f := cost i) (fun a _ ↦ pos i a) hx
    exact (ite_eq_left hv : cost i v = w i).symm.trans_le le

/-- Reserving one admissible set decreases the limit on packings
disjoint from it by one. -/
theorem Limit.beside {V : Type} {P : Finset V → Prop} {k : ℕ}
    (lim : Limit P (k + 1)) {S : Finset V} (hs : P S) :
    Limit (fun T ↦ P T ∧ Disjoint S T) k := by
  intro n f hf pw
  apply Nat.le_of_succ_le_succ
  apply lim (n + 1) (Fin.cons S f)
  · intro i
    cases i using Fin.cases with
    | zero => simpa using hs
    | succ i => simpa using (hf i).1
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · rename_i j
      simpa using (hf j).2
    · rename_i i
      simpa using (hf i).2.symm
    · rename_i i j
      simpa using pw (show i ≠ j from fun h ↦ hij (congrArg Fin.succ h))

end GroupOptimization.GeneralDeltaIP.Packing

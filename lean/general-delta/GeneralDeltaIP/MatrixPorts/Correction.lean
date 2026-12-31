import GeneralDeltaIP.MatrixPorts.Words

/-!
# Correcting the sum over disjoint sets of paid columns

At a coordinate with a paid unit value, every nonzero term must have
that same value, hence must use the same token. Disjointness permits
only one. Elsewhere every term is reversible, so cancel the entire sum.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.MatrixPorts

open Finset Matrix

namespace Rules

variable {a c r : ℕ} {U : Rules a} {e : Fin c ≃ U.Token}
    {A : Matrix (Fin r) (Fin a) ℤ} {S R : Finset (Fin c)}

theorem correction {m : ℕ} {f : Fin m → Finset (Fin c)}
    (disj : Pairwise (fun i j ↦ Disjoint (f i) (f j)))
    (j : Fin a) (x : Fin m → ℤ) (fit : ∀ i, Fits e (f i) j (x i)) :
    ∃ z, U.ok j z ∧ U.ok j (-z) ∧ |(∑ i, x i) + z| ≤ 1 := by
  by_cases rev : ∀ i, U.ok j (-x i)
  · have sums (s : Finset (Fin m)) : U.ok j (∑ i ∈ s, x i) ∧ U.ok j (-(∑ i ∈ s, x i)) := by
      induction s using Finset.induction_on with
      | empty => rw [sum_empty, neg_zero]; exact ⟨U.zero _, U.zero _⟩
      | @insert i s hi ih =>
        rw [sum_insert hi, neg_add]
        exact ⟨U.add _ _ _ (fit i).2.1 ih.1, U.add _ _ _ (rev i) ih.2⟩
    exact ⟨-(∑ i, x i), (sums univ).2, by rw [neg_neg]; exact (sums univ).1, by simp⟩
  obtain ⟨i, hi⟩ := not_forall.mp rev
  have paid : U.Cost j (x i) := ⟨(fit i).1, (fit i).2.1, hi⟩
  obtain ⟨t, ht, et⟩ := (fit i).2.2 hi
  have other (l) (_ : l ∈ univ) (ne : l ≠ i) : x l = 0 := by
    by_contra hn
    have eq := paid.unique (fit l).1 (fit l).2.1 hn
    obtain ⟨u, hu, eu⟩ := (fit l).2.2 (by rwa [eq])
    have same : u = t := e.injective (Subtype.ext (eu.trans et.symm))
    exact disjoint_left.mp (disj ne) hu (same.symm ▸ ht)
  refine ⟨0, U.zero _, by rw [neg_zero]; exact U.zero _, ?_⟩
  rw [sum_eq_single_of_mem i (mem_univ i) other, add_zero]
  exact (fit i).1

end Rules

end GroupOptimization.GeneralDeltaIP.Packing.MatrixPorts

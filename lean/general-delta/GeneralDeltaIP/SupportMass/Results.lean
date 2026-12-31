import GeneralDeltaIP.SetPacking.Results
import GeneralDeltaIP.SupportPacking.Results

/-! # The weight of a packing is bounded by the size of a transversal -/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix Gain

theorem Load.hit {V ι : Type} [Fintype ι] [DecidableEq V] {f : ι → Finset V}
    {w : ι → ℝ} {u : ℝ} (load : Load f w u) (nn : ∀ i, 0 ≤ w i)
    (X : Finset V) (hits : ∀ i, (X ∩ f i).Nonempty) :
    (∑ i, w i) ≤ X.card * u := by
  have empty : univ.filter (fun i ↦ Disjoint (f i) X) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    exact (hits i).ne_empty (disjoint_iff_inter_eq_empty.mp (mem_filter.mp hi).2.symm)
  simpa [empty] using load.deletion nn X

theorem packed_of_transversal {N h b : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {F : Finset (Fin N)} (X : Finset (Fin N)) (small : X.card ≤ b)
    (hits : ∀ x, PositiveWord T F x → (X ∩ used x).Nonempty) :
    Packed (PositiveWord T F) b := by
  intro ι _ f w words nn load
  have le := (support_load words load).hit nn X (fun i ↦ hits _ (words i))
  rw [mul_one] at le
  exact le.trans (Nat.cast_le.mpr small)

end GroupOptimization.GeneralDeltaIP.Packing

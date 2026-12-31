import GeneralDeltaIP.HighLabels.Counts

/-!
# Homogeneous pools of moves

A pigeonhole argument provides one label per active direction. The
two directions use disjoint move indices, so the counts can vary
independently after the labels have been fixed.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.HighMotion

open Finset Matrix Gain

variable {G : Type} [AddCommGroup G] {A : Arm G} {u v : Fin A.n → ℤ}
variable [Fintype G] {t s : Transfer} {m n q : ℕ} {f : Fin n → Fin A.n → ℤ}

theorem pool (many : t = 0 ∨ m ≤ (hits A f t).card)
    (size : Fintype.card G * q ≤ m) :
    ∃ a : G, (t = 0 → a = 0) ∧ ∀ i ≤ q, ∃ S ⊆ hits A f t,
      (∑ r ∈ S, f r) ∘ A.σ = (i : ℤ) • t ∧ A.label (∑ r ∈ S, f r) = (i : ℤ) • a := by
  classical
  by_cases z : t = 0
  · refine ⟨0, fun _ ↦ rfl, fun i _ ↦ ⟨∅, empty_subset _, ?_, ?_⟩⟩ <;> simp [z]
  obtain ⟨a, _, ha⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := hits A f t) (t := univ) (f := fun r ↦ A.label (f r)) (n := q)
    (fun _ _ ↦ mem_univ _) univ_nonempty
    (by rw [card_univ]; exact size.trans (many.resolve_left z))
  refine ⟨a, fun ht ↦ (z ht).elim, ?_⟩
  intro i hi
  obtain ⟨S, sub, card⟩ := exists_subset_card_eq (hi.trans ha)
  have inHits : S ⊆ hits A f t := sub.trans (filter_subset _ _)
  refine ⟨S, inHits, ?_, ?_⟩
  · funext j
    have pure (r) (hr : r ∈ S) : f r (A.σ j) = t j :=
      congrFun (mem_filter.mp (inHits hr)).2 j
    rw [Function.comp_apply, Finset.sum_apply, sum_congr rfl pure, sum_const,
      card, Pi.smul_apply, Nat.cast_smul_eq_nsmul]
  · have same (r) (hr : r ∈ S) : A.label (f r) = a := (mem_filter.mp (sub hr)).2
    rw [map_sum, sum_congr rfl same, sum_const, card, Nat.cast_smul_eq_nsmul]

theorem rectangle (basis : RootBasis t s) (hu : A.Lift u) (hv : A.Lift v)
    (trace : v ∘ A.σ - u ∘ A.σ = (m : ℤ) • (t + s)) (size : Fintype.card G * q ≤ m) :
    ∃ a b : G, (s = 0 → b = 0) ∧ ∀ i ≤ q, ∀ j ≤ q,
      ∃ z, A.Lift (u + z) ∧ A.Lift (v - z) ∧
        z ∘ A.σ = (i : ℤ) • t + (j : ℤ) • s ∧ A.label z = (i : ℤ) • a + (j : ℤ) • b := by
  obtain ⟨l, f, atoms, total, _, box, move⟩ := moves (A := A) hu hv
  obtain ⟨ct, cs⟩ := counts (A := A) basis atoms total box trace
  obtain ⟨a, _, left⟩ := pool (A := A) (f := f) (t := t) (Or.inr ct) size
  obtain ⟨b, bz, right⟩ := pool (A := A) cs size
  refine ⟨a, b, bz, ?_⟩
  intro i hi j hj
  obtain ⟨S, hs, ts, ls⟩ := left i hi
  obtain ⟨T, ht, tt, lt⟩ := right j hj
  have disj : Disjoint S T := by
    obtain ⟨p, _, _, one, _, zero, _⟩ := basis.2.2
    refine disjoint_left.mpr fun r hr hr' ↦ ?_
    have eq := congrFun (((mem_filter.mp (hs hr)).2).symm.trans (mem_filter.mp (ht hr')).2) p
    omega
  refine ⟨_, (move (S ∪ T)).1, (move (S ∪ T)).2, ?_, ?_⟩
  · rw [sum_union disj, ← ts, ← tt]
    rfl
  · rw [sum_union disj, map_add, ls, lt]

end GroupOptimization.GeneralDeltaIP.Packing.HighMotion

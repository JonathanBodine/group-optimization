import GeneralDeltaChallenges.TransferTables

/-! # Summing a short family at a single slot

Every allowed high transfer has the linear price, since its negative
is allowed at the opposite price. If at most one transfer is low,
the rest can be combined into a bounded high correction.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.MatrixTables

open Finset

variable {G : Type} [AddCommGroup G] {T : TransferTable G} {m q : ℕ}

theorem price {t : Transfer} {a : Tag G} (ok : T.allow t a) (hi : t ∈ T.high) :
    a = T.price t := by
  have neg : Tiny (-t) := fun i ↦ by simpa using T.small _ _ ok i
  have eq := T.add _ _ _ _ ok (T.pure _ (T.high.neg_mem hi) neg)
    (by simp [Tiny])
  rw [add_neg_cancel, map_neg, ← sub_eq_add_neg] at eq
  exact sub_eq_zero.mp (T.trivial _ eq)

private theorem correction (hm : m ≤ q) {f : Fin m → Transfer} {b : Fin m → Tag G}
    (ok : ∀ j, T.allow (f j) (b j)) (S : Finset (Fin m))
    (hi : ∀ j ∈ S, f j ∈ T.high) :
    (∑ j ∈ S, f j) ∈ T.high ∧ Box q (∑ j ∈ S, f j) ∧
      (∑ j ∈ S, b j) = T.price (∑ j ∈ S, f j) := by
  refine ⟨T.high.sum_mem hi, ?_, ?_⟩
  · intro i
    rw [Finset.sum_apply]
    refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum (fun j _ ↦ T.small _ _ (ok j) i)).trans ?_)
    have card : S.card ≤ q := (card_le_univ _).trans ((Fintype.card_fin m).le.trans hm)
    simpa using (show (S.card : ℤ) ≤ q by exact_mod_cast card)
  rw [map_sum]
  exact sum_congr rfl fun j hj ↦ price (ok j) (hi j hj)

theorem request (hm : m ≤ q) {f : Fin m → Transfer} {b : Fin m → Tag G}
    (ok : ∀ j, T.allow (f j) (b j))
    (one : ∀ i j, i ≠ j → f i ∉ T.high → f j ∈ T.high) :
    T.Request q (∑ j, f j) (∑ j, b j) := by
  by_cases all : ∀ i, f i ∈ T.high
  · obtain ⟨hi, box, eq⟩ := correction hm ok univ (fun j _ ↦ all j)
    exact ⟨0, _, 0, T.zero, hi, box, (zero_add _).symm, by rw [zero_add, eq]⟩
  obtain ⟨i, low⟩ := not_forall.mp all
  obtain ⟨hi, box, eq⟩ := correction hm ok (univ.erase i)
    (fun j hj ↦ one i j (ne_of_mem_erase hj).symm low)
  refine ⟨f i, _, b i, ok i, hi, box, (add_sum_erase _ _ (mem_univ i)).symm, ?_⟩
  rw [← eq, add_sum_erase _ _ (mem_univ i)]

end GroupOptimization.GeneralDeltaIP.Packing.MatrixTables

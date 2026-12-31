import GeneralDeltaChallenges.MarkedTypes

/-! # A short disjoint subfamily of label zero

With as many items as group elements the prefix sums, including the
empty sum, have a repetition. The intervening items are a nonempty
family to which the short-family hypothesis applies.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.MarkedTypes

open Finset

variable {G I V : Type} [AddCommGroup G] [Fintype G]

private theorem zero_block (g : Fin (Fintype.card G) → G) :
    ∃ S : Finset (Fin (Fintype.card G)), S.Nonempty ∧ ∑ i ∈ S, g i = 0 := by
  let pref (j : Fin (Fintype.card G + 1)) := univ.filter (fun i : Fin (Fintype.card G) ↦
    i.val < j.val)
  let total (j) := ∑ i ∈ pref j, g i
  obtain ⟨p, q, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt total
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  obtain ⟨s, t, lt, same⟩ : ∃ s t, s < t ∧ total s = total t := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨p, q, h, eq⟩
    exact ⟨q, p, h, eq.symm⟩
  have sub : pref s ⊆ pref t := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hi).2 lt⟩
  refine ⟨pref t \ pref s, ?_, ?_⟩
  · have hs : s.val < Fintype.card G := lt_of_lt_of_le lt (Nat.le_of_lt_succ t.isLt)
    exact ⟨⟨s.val, hs⟩, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, lt⟩,
      fun h ↦ (lt_irrefl s.val) (mem_filter.mp h).2⟩⟩
  rw [sum_sdiff_eq_sub sub, sub_eq_zero]
  exact same.symm

/-- In a disjoint family of group order many items, some nonempty
subfamily has value zero. No injectivity of the item list is needed. -/
theorem value_zero (g : I → G) (c : I → ℤ) (L : I → Finset V)
    (test : ∀ m : ℕ, m ≤ Fintype.card G → ∀ f : Fin m → I,
      Pairwise (fun i j ↦ Disjoint (L (f i)) (L (f j))) →
      (∑ i, g (f i)) = 0 → (∑ i, c (f i)) = 0)
    (f : Fin (Fintype.card G) → I)
    (pw : Pairwise fun i j ↦ Disjoint (L (f i)) (L (f j))) :
    ∃ S : Finset (Fin (Fintype.card G)), S.Nonempty ∧ ∑ i ∈ S, c (f i) = 0 := by
  obtain ⟨S, ne, zero⟩ := zero_block (g ∘ f)
  let e := S.orderIsoOfFin rfl
  have reindex {A : Type} [AddCommMonoid A] (a : I → A) :
      ∑ i, a (f (e i).val) = ∑ j ∈ S, a (f j) := by
    rw [← sum_attach S (fun j ↦ a (f j))]
    exact Fintype.sum_equiv e.toEquiv (fun i ↦ a (f (e i).val))
      (fun j ↦ a (f j.val)) fun i ↦ rfl
  refine ⟨S, ne, ?_⟩
  rw [← reindex c]
  apply test S.card (by simpa using card_le_univ S) (fun i ↦ f (e i).val)
  · exact fun _ _ h ↦ pw fun he ↦ h (e.injective (Subtype.ext he))
  rw [reindex g]
  exact zero

end GroupOptimization.GeneralDeltaIP.Packing.MarkedTypes

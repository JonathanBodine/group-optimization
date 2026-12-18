import GroupOptimization.Recognition.Layout

/-!
# Positive bag sizes on a nonempty ground set

In particular every row count in a matrix payload is bounded by
its serialized length. This fact does not follow just from the
stated bound on the number of occurrences.
-/

namespace GroupOptimization.Recognition

open StarRefinement

private theorem isolated {ls : List Link} {id a b : ℕ}
    (h : ∀ l ∈ ls, ¬ l.incident id) (hj : joined ls a b) :
    id = a ↔ id = b := by
  induction hj with
  | rel a b hab =>
    obtain ⟨l, hl, rfl, rfl⟩ := hab
    exact iff_of_false (fun he ↦ h l hl (.inl he)) (fun he ↦ h l hl (.inr he))
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

theorem columns_pos {T : SumTree} {n : ℕ} (hp : 1 ≤ n) (h : T.proper n)
    {b : Bag} (hb : b ∈ T.bags) : 0 < b.edges := by
  by_contra hi
  have hh (l : Link) (hl : l ∈ T.links) : ¬ l.incident b.id := by
    intro ha
    obtain ⟨M, _, hm⟩ := h.2.2.1 b hb
    have he := hm l hl ha
    unfold ProperEnd at he
    split at he <;> omega
  obtain ⟨c, ⟨hc, j, _⟩, _⟩ := h.2.1.2.1 ⟨0, hp⟩
  have hj := h.1.2.2.2.2 _ (List.mem_map_of_mem (f := Bag.id) hb)
    _ (List.mem_map_of_mem (f := Bag.id) hc)
  obtain rfl := List.inj_on_of_nodup_map h.1.2.1 hb hc ((isolated hh hj).mp rfl)
  exact hi (Nat.zero_lt_of_lt j.isLt)

end GroupOptimization.Recognition

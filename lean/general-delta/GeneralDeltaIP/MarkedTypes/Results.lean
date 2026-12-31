import GeneralDeltaIP.MarkedTypes.Prefix
import GeneralDeltaIP.MarkedTypes.Cover
import GeneralDeltaIP.RegionMass.Results

/-! # A mass bound linear in the group order

Split by the sign of the value. No disjoint family of either sign can
reach the group order, since a short subfamily of label zero would
still have strictly signed value. Hit the two classes separately and
charge every weight to a vertex in the union of the hitting sets.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset MarkedTypes

theorem markedTypes : MarkedTypes := by
  intro I V G _ _ _ _ g c L b w D nz size nn hD load test
  let family (p : I → Prop) (S : Finset V) := ∃ i, p i ∧ L i = S
  have small (p) (S) (hs : family p S) : S.card ≤ b := by
    obtain ⟨i, _, rfl⟩ := hs
    exact size i
  have lim (p : I → Prop)
      (sign : (∀ i, p i → 0 < c i) ∨ (∀ i, p i → c i < 0)) :
      Limit (family p) (Fintype.card G) := by
    intro m S hs pw
    choose f good eq using hs
    by_contra! many
    let e := Fin.castLE many.le
    have disj : Pairwise fun i j ↦ Disjoint (L (f (e i))) (L (f (e j))) := by
      intro i j ne
      rw [eq, eq]
      exact pw fun h ↦ ne (Fin.ext (congrArg (fun t : Fin m ↦ t.val) h))
    obtain ⟨s, ne, zero⟩ := value_zero g c L test (f ∘ e) disj
    rcases sign with pos|neg
    · exact (sum_pos (fun i _ ↦ pos _ (good (e i))) ne).ne' zero
    exact (sum_neg (fun i _ ↦ neg _ (good (e i))) ne).ne zero
  let pos := fun i ↦ 0 < c i
  let neg := fun i ↦ c i < 0
  obtain ⟨A, ha, hitA⟩ := cover (small pos) (lim pos (.inl fun _ h ↦ h))
  obtain ⟨B, hb, hitB⟩ := cover (small neg) (lim neg (.inr fun _ h ↦ h))
  have hit (i) : ∃ v ∈ A ∪ B, v ∈ L i := by
    rcases lt_or_gt_of_ne (nz i) with h|h
    · obtain ⟨v, hv, hi⟩ := hitB _ ⟨i, h, rfl⟩
      exact ⟨v, mem_union_right _ hv, hi⟩
    obtain ⟨v, hv, hi⟩ := hitA _ ⟨i, h, rfl⟩
    exact ⟨v, mem_union_left _ hv, hi⟩
  have count : (A ∪ B).card ≤ 2 * Fintype.card G * b := by
    rw [mul_assoc, two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add ha hb)
  refine (mass_of_cover nn (A ∪ B) (fun v i ↦ v ∈ L i) hit (B := D) ?_).trans ?_
  · intro v _
    rw [sum_filter]
    refine (sum_le_sum fun i _ ↦ ?_).trans (load v)
    by_cases h : v ∈ L i <;> simp [h]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) hD

end GroupOptimization.GeneralDeltaIP.Packing

import GeneralDeltaChallenges.SheetPins
import GroupOptimization.Positive.Transversal

/-! # Pinning both signs of a sheet value

The sum of vertex values is modular. Apply the positive transversal
theorem of Paper I to each sign and take the union of the two sets
of pins.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset GroupOptimization.Positive

theorem sheetPins : SheetPins := by
  classical
  intro q
  refine ⟨24 * (q - 1), ?_⟩
  intro G V _ _ _ _ size L empty closed g c zero
  let F := univ.filter fun X ↦ X ∈ L
  have mem (X) : X ∈ F ↔ X ∈ L := by simp [F]
  have ring : UnionInterClosed F := by
    constructor
    · intro X Y hx hy
      exact (mem _).mpr (closed X ((mem X).mp hx) Y ((mem Y).mp hy)).1
    intro X Y hx hy
    exact (mem _).mpr (closed X ((mem X).mp hx) Y ((mem Y).mp hy)).2
  have signed (r : ℝ) :
      ∃ P : Finset V, P.card ≤ 12 * (Fintype.card G - 1) ∧
        ∀ X ∈ F, 0 < r * ((∑ i ∈ X, c i : ℤ) : ℝ) → (X ∩ P).Nonempty := by
    refine transversalBound V G F (fun X ↦ r * ((∑ i ∈ X, c i : ℤ) : ℝ)) g
      ring ((mem _).mpr empty) ?_ (by simp) ?_
    · intro X Y _ _
      rw [← mul_add, ← mul_add, ← Int.cast_add, ← Int.cast_add, add_comm
        (∑ i ∈ X ∩ Y, c i), sum_union_inter]
    intro X hx label
    simp [zero X ((mem X).mp hx) label]
  obtain ⟨P, hp, pos⟩ := signed 1
  obtain ⟨Q, hq, neg⟩ := signed (-1)
  refine ⟨P ∪ Q, (card_union_le _ _).trans (by omega), ?_⟩
  intro X hx disj
  rcases lt_trichotomy (∑ i ∈ X, c i) 0 with lt | eq | gt
  · obtain ⟨i, hi⟩ := neg X ((mem _).mpr hx) (by rw [neg_one_mul, neg_pos]; exact_mod_cast lt)
    obtain ⟨ix, iq⟩ := mem_inter.mp hi
    exact (disjoint_left.mp disj ix (mem_union_right _ iq)).elim
  · exact eq
  obtain ⟨i, hi⟩ := pos X ((mem _).mpr hx) (by rw [one_mul]; exact_mod_cast gt)
  obtain ⟨ix, ip⟩ := mem_inter.mp hi
  exact (disjoint_left.mp disj ix (mem_union_left _ ip)).elim

end GroupOptimization.GeneralDeltaIP.Gain

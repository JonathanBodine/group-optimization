import GeneralDeltaIP.CutHeight.Order

/-! # Distances and heights of a weighted family of cuts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.CutSystem

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {I V G : Type} [DecidableEq V] [Fintype V] [AddCommGroup G]
  {D : CutSystem I V G} {X Y : Finset V} {x y : V} {h : V → ℝ} {L : ℕ}
variable {H : Type} [Fintype H] {S : H → Finset V} {w u : H → ℝ}

omit [Fintype V] in
theorem dist_self : cutDistance S w x x = 0 := by simp [cutDistance]

omit [Fintype V] in
theorem dist_comm (x y : V) : cutDistance S w x y = cutDistance S w y x := by
  unfold cutDistance
  apply sum_congr rfl
  intro i _
  simp only [iff_comm]

omit [Fintype V] in
theorem dist_triangle (nn : ∀ i, 0 ≤ w i) (x y z : V) :
    cutDistance S w x z ≤ cutDistance S w x y + cutDistance S w y z := by
  unfold cutDistance
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hx : x ∈ S i <;> by_cases hy : y ∈ S i <;> by_cases hz : z ∈ S i <;>
    simp [hx,hy,hz] <;> linarith [nn i]

omit [Fintype V] in
theorem dist_height (nn : ∀ i, 0 ≤ w i) (box : ∀ i, w i / 2 ≤ u i ∧ u i ≤ w i) (x y : V) :
    |cutHeight S u x - cutHeight S u y| ≤ cutDistance S w x y := by
  unfold cutHeight
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  have hu : 0 ≤ u i := by linarith [nn i, box i]
  by_cases hx : x ∈ S i <;> by_cases hy : y ∈ S i <;>
    simp [hx,hy,abs_of_nonneg hu,(box i).2]

theorem comparable (ok : ∀ i, S i ∈ D.L)
    (nn : ∀ i, 0 ≤ w i) (box : ∀ i, w i / 2 ≤ u i ∧ u i ≤ w i)
    (imp : D.Implies x y) :
    cutHeight S u x ≤ cutHeight S u y ∧
      cutDistance S w x y ≤ 2 * |cutHeight S u x - cutHeight S u y| := by
  have le : cutHeight S u x ≤ cutHeight S u y := by
    apply sum_le_sum
    intro i _
    have hu : 0 ≤ u i := by linarith [nn i, box i]
    by_cases hx : x ∈ S i
    · simp [hx,imp _ (ok i) hx]
    simp only [ite_eq_right hx]
    split <;> simp [hu]
  refine ⟨le, ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr le), cutHeight, cutHeight,
    ← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hx : x ∈ S i
  · simp [hx, imp _ (ok i) hx]
  by_cases hy : y ∈ S i <;> simp [hx,hy]
  linarith [box i]

theorem weighted (ok : ∀ i, S i ∈ D.L) (nn : ∀ i, 0 ≤ w i) (locality : D.Local S w L)
    (box : ∀ i, w i / 2 ≤ u i ∧ u i ≤ w i) : D.Height (cutHeight S u) L := by
  refine ⟨fun t ↦ closed ?_, fun i x hx y hy ↦
    (dist_height nn box x y).trans (locality _ _ hx _ hy)⟩
  intro x hx y imp
  exact mem_above.mpr ((mem_above.mp hx).trans (comparable ok nn box imp).1)

end GroupOptimization.GeneralDeltaIP.Packing.CutSystem

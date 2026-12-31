import GeneralDeltaChallenges.BoxStep

/-! # Splitting a tangent direction along an oriented half step

A tight pair has even total on the doubled grid, so both ends changed
or neither did. The unchanged part therefore preserves the original
tangent inequalities. On the changed part the signs give the rules of
the motion, and retained outward bounds forbid positive components.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable.Box

open Clause (Literal)
open scoped Classical

variable {V : Type} {s : Step V} {x t : V → ℤ}

private theorem split_grid (t : V → ℤ) (i : Literal V) :
    2 * atLit (grid t) i = ((atLit t i : ℤ) : ℚ) := by
  rcases i with ⟨i,b⟩
  cases b <;> simp [atLit, act, grid] <;> ring

private theorem split_close (h : s.close x t) (i : Literal V) :
    atLit t i = 2 * atLit x i +
      (if i.1 ∈ s.D then (if i.2 = s.dir i.1 then 1 else -1) else 0) := by
  rcases i with ⟨i,b⟩
  cases b <;> cases e : s.dir i <;> by_cases hi : i ∈ s.D <;>
    simp [atLit, act, h i, hi, e] <;> omega

private theorem split_parity (h : s.close x t) (i j : Literal V) {b : ℤ}
    (eq : atLit (grid t) i + atLit (grid t) j = (b : ℚ)) :
    i.1 ∈ s.D ↔ j.1 ∈ s.D := by
  have doubled : ((atLit t i : ℤ) : ℚ) + ((atLit t j : ℤ) : ℚ) = 2 * (b : ℚ) := by
    rw [← split_grid, ← split_grid, ← mul_add, eq]
  have total : atLit t i + atLit t j = 2 * b := by exact_mod_cast doubled
  rw [split_close h i, split_close h j] at total
  by_cases hi : i.1 ∈ s.D <;> by_cases hj : j.1 ∈ s.D <;> simp [hi,hj] at total ⊢
  all_goals split_ifs at total <;> omega

private theorem split_still (s : Step V) (v : V → ℚ) (i : Literal V) :
    atLit (s.still v) i = if i.1 ∈ s.D then 0 else atLit v i := by
  by_cases hi : i.1 ∈ s.D <;> simp [atLit, Step.still, hi, act]

private theorem split_negative (s : Step V) (v : V → ℚ) (i : V) :
    atLit v (s.neg i) = -s.orient v i := by
  cases e : s.dir i <;> simp [atLit, Step.neg, Step.orient, act, e]

theorem splitStep : SplitStep := by
  intro V C s x t _ close _ T sub v hv
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i eq
    rw [split_still]
    split
    · exact le_rfl
    exact hv.1 i eq
  · intro i j edge eq
    simp only [split_still, split_parity close i j eq]
    split
    · simp
    exact hv.2.1 i j edge eq
  · intro i eq
    rw [split_grid] at eq
    have hi : atLit t i = allLimits x i := by exact_mod_cast eq
    rw [split_close close i, allLimits] at hi
    have changed : i.1 ∈ s.D := by
      by_contra out
      rw [ite_eq_right out] at hi
      omega
    rw [split_still, ite_eq_left changed]
  · intro i out
    exact ite_eq_right out
  · rintro i j ⟨hi,hj,edge,eq⟩
    have le := hv.2.1 _ _ edge eq
    rw [split_negative, ← sub_eq_add_neg] at le
    rw [Step.moving, Step.moving, ite_eq_left hi, ite_eq_left hj]
    exact sub_nonpos.mp le
  · rintro i j ⟨hi,hj,edge,eq⟩
    rw [Step.moving, Step.moving, ite_eq_left hi, ite_eq_left hj]
    exact hv.2.1 _ _ edge eq
  intro i hi
  have pin : s.pos i ∈ s.pins T := Finset.mem_image_of_mem _ hi
  have eq : atLit t (s.pos i) = limits C x (s.pins T) (s.pos i) := by
    rw [split_close close, limits, ite_eq_left pin]
    simp [Step.pos, sub hi]
  rw [Step.moving, ite_eq_left (sub hi)]
  exact hv.2.2 (s.pos i) (by rw [split_grid, eq])

end GroupOptimization.GeneralDeltaIP.Stable.Box

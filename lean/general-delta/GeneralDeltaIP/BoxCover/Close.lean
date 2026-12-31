import GeneralDeltaChallenges.BoxCover

/-! # From the doubled grid to an orientation of the changed sites -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Box

open Finset
open scoped Classical

open Matrix
open Clause (Literal)

variable {V H : Type} {C : System V} {x t w : V → ℤ} {s : Step V}

theorem near_grid (h : region C (allLimits x) (grid t)) (i : V) :
    |t i - 2 * x i| ≤ 1 := by
  have p := h.2.2 (i, true)
  have m := h.2.2 (i, false)
  simp [atLit, act, grid, allLimits] at p m
  rw [abs_le]
  constructor
  · have b : (-1 : ℚ) ≤ (t i : ℚ) - 2 * (x i : ℚ) := by linarith
    exact_mod_cast b
  have b : (t i : ℚ) - 2 * (x i : ℚ) ≤ 1 := by linarith
  exact_mod_cast b

theorem find_step [Fintype V] (h : region C (allLimits x) (grid t)) :
    ∃ s : Step V, s.close x t := by
  let s : Step V := ⟨univ.filter (fun i ↦ t i ≠ 2 * x i),fun i ↦ decide (2 * x i < t i)⟩
  refine ⟨s,?_⟩
  intro i
  have b := abs_le.mp (near_grid h i)
  simp [s,act]
  split_ifs <;> omega

theorem relax {z : V → ℚ} (h : region C (allLimits x) z) (P : Finset (Literal V)) :
    region C (limits C x P) z := by
  refine ⟨h.1,h.2.1,?_⟩
  intro i
  unfold limits
  split
  · exact h.2.2 i
  have u : atLit z i ≤ (C.k : ℚ) := (h.1 i).trans (by exact_mod_cast C.box i)
  push_cast
  exact mul_le_mul_of_nonneg_left u (by norm_num)

end GroupOptimization.GeneralDeltaIP.Stable.Box

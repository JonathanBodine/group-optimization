import GeneralDeltaIP.Flips.Basic

/-! # Moving halfway along a closed flip -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] {G : Graph V} {A Y D : Finset V}

/-- An endpoint still at one forces its entire neighborhood to zero. -/
private theorem forced_zero (ind : Independent G Y) (cl : closed G A Y D)
    {i j : V} (old : i ∈ Y) (fixed : i ∉ D) (adj : G.adj i j) : mid Y D j = 0 := by
  have out : j ∉ Y := fun hj ↦ ind old hj adj
  have keep : j ∉ D := fun hj ↦ fixed (cl.2 j hj out i old (G.sym adj))
  simp [mid, keep, out]

private theorem mid_feasible (sub : Y ⊆ A) (ind : Independent G Y) (cl : closed G A Y D) :
    Relax.Feasible G A (mid Y D) := by
  have half (i : V) (h : ¬ (i ∈ Y ∧ i ∉ D)) : mid Y D i ≤ 1/2 := by
    by_cases hi : i ∈ D
    · simp [mid, hi]
    have out : i ∉ Y := fun hY ↦ h ⟨hY, hi⟩
    norm_num [mid, hi, out]
  constructor
  · intro i
    unfold mid
    split_ifs <;> norm_num
  · intro i
    unfold mid
    split_ifs <;> norm_num
  · intro i h
    simp [mid, show i ∉ D from fun hi ↦ h (cl.1 hi), show i ∉ Y from fun hi ↦ h (sub hi)]
  · intro i _ j _ adj
    by_cases hi : i ∈ Y ∧ i ∉ D
    · rw [forced_zero ind cl hi.1 hi.2 adj]
      simp [mid, hi.1, hi.2]
    by_cases hj : j ∈ Y ∧ j ∉ D
    · rw [forced_zero ind cl hj.1 hj.2 (G.sym adj)]
      simp [mid, hj.1, hj.2]
    linarith [half i hi, half j hj]

private theorem cast_sum [Fintype V] (S : Finset V) (w : V → ℤ) :
    ((∑ i ∈ S, w i : ℤ) : ℚ) = ∑ i, if i ∈ S then (w i : ℚ) else 0 := by
  rw [← sum_filter]
  simp

theorem halfway : Halfway := by
  intro V _ _ G A w Y D sub ind cl
  refine ⟨mid_feasible sub ind cl, ?_⟩
  change 2 * (Relax.profit w (mid Y D) - _) = ((∑ i ∈ D, signed Y w i : ℤ) : ℚ)
  rw [Relax.profit, cast_sum, cast_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ D <;> by_cases hy : i ∈ Y <;>
    simp [mid, signed, hi, hy] <;> ring

end GroupOptimization.GeneralDeltaIP.Stable

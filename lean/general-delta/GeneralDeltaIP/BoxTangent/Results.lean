import GeneralDeltaChallenges.BoxGeometry

/-! # Local and global optimality in the signed box

Tight rows allow every positive step in a tangent direction. Each slack
row allows all sufficiently small positive rational steps. Finiteness
gives a common step, even when the optimum lies on a face.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable.Box

open Clause (Literal)
open Filter Topology Matrix

private theorem tangent_row {x b v : ℚ} (feas : x ≤ b) (tight : x = b → v ≤ 0) :
    ∀ᶠ t : ℚ in 𝓝[>] 0, x + t * v ≤ b := by
  rcases le_or_gt v 0 with h | h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (show 0 < t from ht).le h)).trans feas
  have slack : x < b := feas.lt_of_ne fun e ↦ h.not_ge (tight e)
  have pos : 0 < (b - x) / v := div_pos (sub_pos.mpr slack) h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds pos)] with t ht
  have small : t * v < b - x := (lt_div_iff₀ h).mp ht
  linarith

variable {V : Type} [Fintype V]

private theorem tangent_step {C : System V} {d : Literal V → ℤ} {z v : V → ℚ}
    (feas : region C d z) (h : tangent C d z v) :
    ∀ᶠ t : ℚ in 𝓝[>] 0, region C d (z + t • v) := by
  have move (i : Literal V) (t : ℚ) :
      atLit (z + t • v) i = atLit z i + t * atLit v i := by
    rcases i with ⟨i, b⟩
    cases b <;> simp [atLit, act, add_comm]
  have unary (i) : ∀ᶠ t : ℚ in 𝓝[>] 0, atLit (z + t • v) i ≤ (C.upper i : ℚ) := by
    simp_rw [move]
    exact tangent_row (feas.1 i) (h.1 i)
  have pairs (i j) : ∀ᶠ t : ℚ in 𝓝[>] 0, edge C i j →
      atLit (z + t • v) i + atLit (z + t • v) j ≤ (C.bound i j : ℚ) := by
    by_cases e : edge C i j
    · filter_upwards [tangent_row (feas.2.1 i j e) (h.2.1 i j e)] with t ht _
      rw [move, move]
      linarith
    exact Eventually.of_forall fun _ he ↦ (e he).elim
  have extra (i) : ∀ᶠ t : ℚ in 𝓝[>] 0, 2 * atLit (z + t • v) i ≤ (d i : ℚ) := by
    have sign (eq : 2 * atLit z i = (d i : ℚ)) : 2 * atLit v i ≤ 0 := by
      linarith [h.2.2 i eq]
    filter_upwards [tangent_row (feas.2.2 i) sign] with t ht
    rw [move]
    linarith
  exact (eventually_all.mpr unary).and
    ((eventually_all.mpr fun i ↦ eventually_all.mpr (pairs i)).and (eventually_all.mpr extra))

theorem nonpositive : Nonpositive := by
  intro V _ C d w z v opt h
  obtain ⟨t, ht, pos⟩ := ((tangent_step opt.1 h).and self_mem_nhdsWithin).exists
  have le := opt.2 _ ht
  change (fun i ↦ (w i : ℚ)) ⬝ᵥ (z + t • v) ≤ (fun i ↦ (w i : ℚ)) ⬝ᵥ z at le
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, add_le_iff_nonpos_right] at le
  exact nonpos_of_mul_nonpos_right le (show 0 < t from pos)

theorem sufficient (C : System V) (d : Literal V → ℤ) (w : V → ℤ) (z : V → ℚ)
    (feas : region C d z) (h : ∀ v, tangent C d z v → profit w v ≤ 0) :
    best C d w z := by
  refine ⟨feas, fun y hy ↦ ?_⟩
  have diff (i : Literal V) : atLit (y - z) i = atLit y i - atLit z i := by
    rcases i with ⟨i, b⟩
    cases b <;> simp [atLit, act, sub_eq_add_neg, add_comm]
  have dir : tangent C d z (y - z) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i tight
      rw [diff, tight]
      exact sub_nonpos.mpr (hy.1 i)
    · intro i j e tight
      rw [diff, diff]
      linarith [hy.2.1 i j e]
    intro i tight
    rw [diff]
    linarith [hy.2.2 i]
  have le : (fun i ↦ (w i : ℚ)) ⬝ᵥ (y - z) ≤ 0 := h _ dir
  rw [dotProduct_sub, sub_nonpos] at le
  exact le

end GroupOptimization.GeneralDeltaIP.Stable.Box

import GeneralDeltaIP.BoxGrid.Direction

/-! # Half-integrality and uniqueness for separating prices -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Box

open Clause (Literal)
open Finset Matrix

variable {n : ℕ} {C : System (Fin n)} {d : Literal (Fin n) → ℤ} {z : Fin n → ℚ}

private theorem box_bounds (h : region C d z) (i : Fin n) :
    -(C.k : ℚ) ≤ z i ∧ z i ≤ C.k := by
  have up (j) : atLit z j ≤ C.k := (h.1 j).trans (by exact_mod_cast C.box j)
  have lo : -z i ≤ C.k := up (i, false)
  exact ⟨neg_le.mp lo, up (i, true)⟩

private theorem step_box (h : region C d z) : restricts C.k (Residue.step ∘ z) := by
  intro i
  change |Residue.step (z i)| ≤ _
  by_cases zero : C.k = 0
  · have bounds := box_bounds h i
    rw [zero, Nat.cast_zero, neg_zero] at bounds
    have eq : z i = ((0 : ℤ) : ℚ) := by simpa using bounds.2.antisymm bounds.1
    rw [eq, Residue.integral]
    simp [zero]
  exact (Residue.bound _).trans (by omega)

private theorem profit_lift (w x : Fin n → ℤ) :
    profit w (lifted x) = ((w ⬝ᵥ x : ℤ) : ℚ) := by
  simp [profit, lifted, dotProduct]

private theorem profit_grid (w x : Fin n → ℤ) :
    profit w (grid x) = ((w ⬝ᵥ x : ℤ) : ℚ) / 2 := by
  simp [profit, grid, dotProduct, sum_div, mul_div_assoc]

theorem halfGridOfTangent (h : Nonpositive) : HalfGrid := by
  intro n C d w z sep opt
  let v := Residue.step ∘ z
  obtain ⟨pos, neg⟩ := Residue.directions C d z
  have up := h C d w z (lifted v) opt pos
  have lo := h C d w z (-(lifted v)) opt neg
  have eq : profit w (-(lifted v)) = -profit w (lifted v) := by
    simp [profit, sum_neg_distrib]
  rw [eq] at lo
  have zero : profit w (lifted v) = 0 := by linarith
  rw [profit_lift] at zero
  have vz : v = 0 := sep v 0 (step_box opt.1) (by intro i; simp) (by simpa using zero)
  have half (i) : ∃ t : ℤ, 2 * z i = t := Residue.twice (congrFun vz i)
  choose t ht using half
  refine ⟨t, ?_, funext fun i ↦ ?_⟩
  · intro i
    have bound : |(t i : ℚ)| ≤ 2 * C.k := by
      rw [← ht i, abs_le]
      constructor <;> linarith [box_bounds opt.1 i]
    exact_mod_cast bound
  · unfold grid
    linarith [ht i]

theorem uniqueOfGrid (h : HalfGrid) : Unique := by
  intro n C d w z y sep bestZ bestY
  have eq := (bestY.2 z bestZ.1).antisymm (bestZ.2 y bestY.1)
  obtain ⟨t, ht, rfl⟩ := h C d w z sep bestZ
  obtain ⟨u, hu, rfl⟩ := h C d w y sep bestY
  rw [profit_grid, profit_grid] at eq
  have same : ((w ⬝ᵥ t : ℤ) : ℚ) = ((w ⬝ᵥ u : ℤ) : ℚ) := by linarith
  exact congrArg grid (sep t u ht hu (Int.cast_injective same))

end GroupOptimization.GeneralDeltaIP.Stable.Box

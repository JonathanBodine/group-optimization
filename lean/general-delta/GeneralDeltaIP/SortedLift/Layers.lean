import GeneralDeltaChallenges.SortedLift

/-! # Removing the least layer leaves the remaining layers in order -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

variable {N : ℕ}

private theorem quotient {a b q : ℤ} (hb : 0 < b) (lo : q*b ≤ a) (hi : a < (q+1)*b) :
    a / b = q := by
  have h₁ := (Int.le_ediv_iff_mul_le hb).mpr lo
  have h₂ := mt (Int.le_ediv_iff_mul_le hb).mp hi.not_ge
  omega

private theorem tail_div (a : ℤ) (j : Fin N) :
    (a - a / ((N:ℤ)+1) + j.val) / N = (a + (j.val+1:ℤ)) / ((N:ℤ)+1) := by
  let q := a / ((N:ℤ)+1)
  have := j.isLt
  have pos : (0:ℤ) < N := by omega
  have pos' : (0:ℤ) < N+1 := by omega
  have lo : q * ((N:ℤ)+1) ≤ a := (Int.le_ediv_iff_mul_le pos').mp le_rfl
  have hi : a < (q+1) * ((N:ℤ)+1) :=
    lt_of_not_ge fun h ↦ (show ¬ q+1 ≤ q by omega) ((Int.le_ediv_iff_mul_le pos').mpr h)
  have range : (0:ℤ) ≤ j.val ∧ (j.val:ℤ) < N := by omega
  change (a - q + j.val) / (N:ℤ) = _
  by_cases h : a - q + j.val < (q+1) * N
  · exact (quotient pos (q := q) (by linarith) h).trans
      (quotient pos' (by linarith) (by linarith)).symm
  exact (quotient pos (q := q+1) (le_of_not_gt h) (by linarith)).trans
    (quotient pos' (by linarith) (by linarith)).symm

theorem layer_tail (h : Fin 3 → ℤ) (j : Fin N) :
    layer N (h - layer (N+1) h 0) j = layer (N+1) h j.succ := by
  funext i
  simpa [layer] using tail_div (h i) j

theorem layer_mono (h : Fin 3 → ℤ) {i j : Fin N} (le : i ≤ j) :
    layer N h i ≤ layer N h j := by
  intro k
  exact Int.ediv_le_ediv (by omega) (by omega)

theorem layer_sum (h : Fin 3 → ℤ) (pos : 0 < N) : ∑ j, layer N h j = h := by
  induction N generalizing h with
  | zero => omega
  | succ N ih =>
    cases N with
    | zero => ext; simp [layer]
    | succ N =>
      rw [Fin.sum_univ_succ]
      simp_rw [← layer_tail]
      rw [ih _ (Nat.succ_pos _),add_sub_cancel]

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted

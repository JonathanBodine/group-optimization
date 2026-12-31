import GeneralDeltaChallenges.HeightPacking

/-!
# Bounding the range of a monotone height by a cut limit

Between two sufficiently separated heights, place `k + 1` thresholds
at spacing `L + 1`. Each defines a proper upper set. The oscillation
bound on an occurrence prevents it from crossing two thresholds.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

theorem heightRange : HeightRange := by
  intro V E _ occ k L hL limit H mono osc x y
  by_contra! gap
  let level (i : Fin (k + 1)) : ℝ := H x + ((i.val : ℝ) + 1) * (L + 1)
  let U (i : Fin (k + 1)) := {v | level i ≤ H v}
  have width : 0 < L + 1 := by positivity
  have cuts (i) : UpCut (U i) := by
    refine ⟨fun _ _ h hv ↦ le_trans hv (mono h), ⟨y, ?_⟩, ⟨x, ?_⟩⟩
    · have hi : (i.val : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      change level i ≤ H y
      unfold level
      linarith [mul_le_mul_of_nonneg_right (add_le_add_left hi 1) width.le]
    · change ¬ level i ≤ H x
      exact not_le.mpr (lt_add_of_pos_right _ (by positivity))
  have order (e i j) (hi : Straddles (occ e) (U i)) (hj : Straddles (occ e) (U j)) :
      i ≤ j := by
    by_contra! lt
    obtain ⟨a, ha, high⟩ := hi.1
    obtain ⟨b, hb, low⟩ := hj.2
    change level i ≤ H a at high
    change ¬ level j ≤ H b at low
    have step : (j.val : ℝ) + 1 ≤ i.val := by
      exact_mod_cast (show j.val + 1 ≤ i.val from lt)
    unfold level at high low
    linarith [mul_le_mul_of_nonneg_right step width.le, osc e b hb a ha]
  exact (Nat.not_succ_le_self k) (limit _ U cuts fun e i j hi hj ↦
    le_antisymm (order e i j hi hj) (order e j i hj hi))

end GroupOptimization.GeneralDeltaIP.Packing

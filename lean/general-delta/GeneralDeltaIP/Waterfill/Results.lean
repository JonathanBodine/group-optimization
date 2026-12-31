import GeneralDeltaChallenges.Waterfill

/-! # Monotone allocation by a common threshold

For each vertex the total share varies continuously from at least the
requested height to zero. If the height rises by more than twice the
total possible score drift, the threshold must decrease sufficiently
to offset every individual score decrease.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset

variable {ι : Type} [Fintype ι]

private theorem threshold (r : ι → ℝ) {h : ℝ} (nn : 0 ≤ h) (high : ∃ i, h ≤ r i) :
    ∃ u : ℝ, 0 ≤ u ∧ (∑ i, max 0 (r i - u)) = h := by
  obtain ⟨i, hi⟩ := high
  obtain ⟨j, _, top⟩ := univ.exists_max_image r ⟨i, mem_univ _⟩
  let f := fun u : ℝ ↦ ∑ k, max 0 (r k - u)
  have cont : Continuous f := continuous_finsetSum _ fun _ _ ↦
    continuous_const.max (continuous_const.sub continuous_id)
  have lo : f (r j) ≤ h := by
    have eq : f (r j) = 0 := sum_eq_zero fun k hk ↦
      max_eq_left (sub_nonpos.mpr (top k hk))
    exact eq.trans_le nn
  have hi' : h ≤ f 0 := by
    refine le_trans ?_ (single_le_sum (f := fun k ↦ max 0 (r k - 0))
      (fun _ _ ↦ le_max_left _ _) (mem_univ i))
    rw [sub_zero]
    exact hi.trans (le_max_right _ _)
  have pos := (nn.trans hi).trans (top i (mem_univ _))
  obtain ⟨u, hu, eq⟩ := intermediate_value_Icc' pos cont.continuousOn ⟨lo, hi'⟩
  exact ⟨u, hu.1, eq⟩

private theorem threshold_drop {r s : ι → ℝ} {u v t : ℝ} (ht : 0 ≤ t)
    (close : ∀ i, |r i - s i| ≤ t)
    (rise : (∑ i, max 0 (r i - u)) + 2 * Fintype.card ι * t < ∑ i, max 0 (s i - v)) :
    v + t ≤ u := by
  by_contra! small
  have bound (i) : max 0 (s i - v) ≤ max 0 (r i - u) + 2 * t := by
    apply max_le
    · exact add_nonneg (le_max_left _ _) (by positivity)
    linarith [(abs_le.mp (close i)).1, le_max_right 0 (r i - u)]
  have total := sum_le_sum (s := univ) (fun i _ ↦ bound i)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at total
  linarith

theorem waterfill : Waterfill := by
  intro ι _ V h score δ t ht gap nn high
  choose u pos fill using fun v ↦ threshold (score v) (nn v) (high v)
  refine ⟨fun v i ↦ max 0 (score v i - u v), fun _ _ ↦ le_max_left _ _, fill, ?_, ?_⟩
  · intro v i active
    exact lt_of_le_of_lt (pos v) (sub_pos.mp ((lt_max_iff.mp active).resolve_left (lt_irrefl _)))
  intro v w rise close i
  have drop : u w + t ≤ u v := threshold_drop ht close (by
    rw [fill, fill]
    exact (add_lt_add_right gap _).trans_le rise)
  exact max_le_max le_rfl (by linarith [(abs_le.mp (close i)).2])

end GroupOptimization.GeneralDeltaIP.Gain

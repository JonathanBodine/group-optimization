import GeneralDeltaChallenges.LayerCake

/-! # A superlevel set with at least the average weighted score

Raise the baseline to the next height and compare the score of this
first layer with the score selected recursively above it. Taking the
better one allows signed coefficients and an empty last layer.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset
open scoped Classical

private theorem above_baseline {V : Type} [Fintype V] (h c : V → ℝ)
    (H : ℝ) (bound : ∀ v, h v ≤ H) (S : Finset V) (a : ℝ)
    (mem : ∀ v, v ∈ S ↔ a < h v) :
    ∃ t : ℝ, a < t ∧ ∑ v ∈ S, c v * (h v - a) ≤
      (H - a) * ∑ v ∈ univ.filter (fun v ↦ t ≤ h v), c v := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · have no (v) : ¬ a + 1 ≤ h v := by
        have le : h v ≤ a := le_of_not_gt (fun lt ↦ notMem_empty v ((mem v).mpr lt))
        linarith
      exact ⟨a + 1, by simp [no]⟩
    obtain ⟨i, hi, low⟩ := S.exists_min_image h hs
    have pos := (mem i).mp hi
    have first : univ.filter (fun v ↦ h i ≤ h v) = S := by
      ext v
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun hv ↦ (mem v).mpr (pos.trans_le hv), low v⟩
    let U := univ.filter (fun v ↦ h i < h v)
    have tail (v) : v ∈ U ↔ h i < h v := by simp [U]
    have sub : U ⊂ S := by
      refine ⟨fun v hv ↦ (mem v).mpr (pos.trans ((tail v).mp hv)), ?_⟩
      exact fun rev ↦ (lt_irrefl _) ((tail i).mp (rev hi))
    obtain ⟨t, ht, score⟩ := ih U sub (h i) tail
    have split : ∑ v ∈ S, c v * (h v - a) =
        (h i - a) * ∑ v ∈ S, c v + ∑ v ∈ U, c v * (h v - h i) := by
      rw [mul_sum, sum_subset sub.1, ← sum_add_distrib]
      · exact sum_congr rfl (fun v _ ↦ by ring)
      intro v hv hv'
      have eq := (low v hv).antisymm (le_of_not_gt (mt (tail v).mpr hv'))
      rw [eq, sub_self, mul_zero]
    rw [split]
    rcases le_total (∑ v ∈ S, c v) (∑ v ∈ univ.filter (fun v ↦ t ≤ h v), c v) with le | le
    · refine ⟨t, pos.trans ht, ?_⟩
      linarith [mul_le_mul_of_nonneg_left le (sub_nonneg.mpr pos.le)]
    refine ⟨h i, pos, ?_⟩
    rw [first]
    linarith [mul_le_mul_of_nonneg_left le (sub_nonneg.mpr (bound i))]

theorem layerCake : LayerCake := by
  intro V _ h c H _ box
  let S := univ.filter (fun v ↦ 0 < h v)
  have mem (v) : v ∈ S ↔ 0 < h v := by simp [S]
  obtain ⟨t, ht, score⟩ := above_baseline h c H (fun v ↦ (box v).2) S 0 mem
  simp only [sub_zero] at score
  refine ⟨t, ht, ?_⟩
  rw [← sum_subset (subset_univ S)]
  · exact score
  intro v _ hv
  rw [(le_of_not_gt (mt (mem v).mpr hv)).antisymm (box v).1, mul_zero]

end GroupOptimization.GeneralDeltaIP.Gain

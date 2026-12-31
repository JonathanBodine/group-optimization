import GeneralDeltaIP.FlowOrder.Space

/-! # Choosing a radius by a finite interval count -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

variable {I : Type}

/-- Extend a common radius as long as the overlap pays for the extension. -/
theorem average (s : Finset I) (lo hi w : I → ℚ) (k : ℕ)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ hi i - lo i ≤ w i)
    (bound : ∑ i ∈ s, w i < ((k:ℚ)+1)/16) :
    ∃ r : ℚ, 1/8 ≤ r ∧ r ≤ 3/16 ∧
      (s.filter fun i ↦ lo i ≤ r ∧ r < hi i).card ≤ k := by
  let spent (r : ℚ) (i : I) := max 0 (min r (hi i) - lo i)
  let feasible (r : ℚ) := ((k:ℚ)+1) * (r-1/8) ≤ ∑ i ∈ s, spent r i
  let R := (insert (1/8:ℚ) (s.image hi)).filter feasible
  have init : 1/8 ∈ R := by
    refine mem_filter.mpr ⟨mem_insert_self ..,?_⟩
    unfold feasible
    rw [sub_self,mul_zero]
    exact sum_nonneg fun i _ ↦ le_max_left ..
  let r := R.max' ⟨_,init⟩
  have hr : feasible r := (mem_filter.mp (R.max'_mem _)).2
  refine ⟨r,le_max' _ _ init,?_,?_⟩
  · have h : ∑ i ∈ s, spent r i ≤ ∑ i ∈ s, w i := by
      refine sum_le_sum fun i hi' ↦ max_le (hw i hi').1 ?_
      exact (sub_le_sub (min_le_right ..) le_rfl).trans (hw i hi').2
    unfold feasible at hr
    nlinarith [h,show 0 ≤ (k : ℚ) by positivity]
  let F := s.filter fun i ↦ lo i ≤ r ∧ r < hi i
  by_contra! bad
  change k < F.card at bad
  have big : (k:ℚ)+1 ≤ F.card := by exact_mod_cast Nat.succ_le_of_lt bad
  obtain ⟨i,hi',small⟩ := F.exists_min_image hi (card_pos.mp (by omega))
  have lt : r < hi i := (mem_filter.mp hi').2.2
  have step (j) (hj : j ∈ s) : (if j ∈ F then hi i - r else 0) ≤
      spent (hi i) j - spent r j := by
    split
    · rename_i h
      obtain ⟨a,b⟩ := (mem_filter.mp h).2
      simp only [spent,min_eq_left (small _ h),min_eq_left b.le]
      grind
    exact sub_nonneg.mpr (max_le_max le_rfl (sub_le_sub (min_le_min lt.le le_rfl) le_rfl))
  have total := sum_le_sum step
  rw [← sum_filter,show s.filter (· ∈ F) = F from filter_mem_eq_inter .. |>.trans
    (inter_eq_right.mpr (filter_subset ..)),sum_const,nsmul_eq_mul,sum_sub_distrib] at total
  have mem : hi i ∈ R := by
    refine mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem hi (mem_filter.mp hi').1),?_⟩
    unfold feasible at *
    linarith [mul_le_mul_of_nonneg_right big (sub_nonneg.mpr lt.le)]
  exact lt.not_ge (le_max' _ _ mem)

end GroupOptimization.GeneralDeltaIP.Flow.Orders

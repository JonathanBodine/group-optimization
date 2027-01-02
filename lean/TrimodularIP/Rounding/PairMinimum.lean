import TrimodularIP.Rounding.FourMarks

/-! # Pair minima in the site projection of Appendix A.4 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Neighbors

open Circuits Sites Representatives
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {i k : ι} {S : Finset ι} {x v : ι → ℤ}

/-- Remove one circuit conforming to the difference from the original point.
Only the changed site is affected among the prescribed readings. -/
theorem remove_site (hv : UnitSpace V) (hk : k ∈ S) (hx : ConePoint V x)
    (hp : ConePoint V v) (hi : v i = 0)
    (hs : ∀ s ∈ S, v s = x s + (if s = k then 1 else 0)) :
    ∃ w, ConePoint V w ∧ (∀ s ∈ S, w s = x s) ∧ w i ≤ 1 := by
  have he : (realVec v - realVec x) k = 1 := by simp [hs k hk]
  obtain ⟨q, hq, hc, hn⟩ := conformalAt hv.stable (V.sub_mem hp.1 hx.1)
    (i := k) (by simp [he])
  have hu := fun j ↦ abs_le.mp (hv.unit _ hq j)
  have hqk : q k = 1 := by
    have hz := (hc k).2
    rw [he, mul_one] at hz
    have : 0 ≤ q k := by simpa using hz
    have := hu k
    omega
  refine ⟨v - q, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [show realVec (v - q) = realVec v - realVec q by ext; simp]
    exact V.sub_mem hp.1 hq.elementary.mem
  · apply sub_nonneg.mpr
    intro j
    by_cases hj : q j ≤ 0
    · exact hj.trans (hp.2 j)
    have hpos : 0 < realVec q j := by simpa using lt_of_not_ge hj
    have hne : (realVec v - realVec x) j ≠ 0 := fun h ↦ hpos.ne' ((hc j).1 h)
    have hlt := lt_of_le_of_ne (nonneg_of_mul_nonneg_right (hc j).2 hpos) hne.symm
    have h : x j < v j := by simpa using (sub_pos.mp hlt)
    exact (hu j).2.trans (show 0 < v j from lt_of_le_of_lt (hx.2 j) h)
  · intro s h
    by_cases hsk : s = k
    · subst s
      simp [hs k hk, hqk]
    have hz : q s = 0 := by simpa using (hc s).1 (by simp [hs s h, hsk])
    simp [hs s h, hz, hsk]
  · rw [Pi.sub_apply, hi]
    have := hu i
    omega

/-- The minimum over integral points is either zero or one. -/
theorem pair_minimum (hv : UnitSpace V) (hk : k ∈ S) (hx : ConePoint V x)
    (hp : ConePoint V v) (hi : v i = 0)
    (hs : ∀ s ∈ S, v s = x s + (if s = k then 1 else 0)) :
    ∃ w, ConePoint V w ∧ (∀ s ∈ S, w s = x s) ∧ w i ≤ 1 ∧
      ∀ z, ConePoint V z → (∀ s ∈ S, z s = x s) → w i ≤ z i := by
  by_cases h : ∃ z, ConePoint V z ∧ (∀ s ∈ S, z s = x s) ∧ z i = 0
  · obtain ⟨z, hz, he, h0⟩ := h
    exact ⟨z, hz, he, h0.le.trans zero_le_one, fun _ hy _ ↦ h0.le.trans (hy.2 i)⟩
  obtain ⟨w, hw, he, hb⟩ := remove_site hv hk hx hp hi hs
  refine ⟨w, hw, he, hb, fun z hz hzs ↦ hb.trans ?_⟩
  exact lt_of_le_of_ne (show 0 ≤ z i from hz.2 i) (fun e ↦ h ⟨z, hz, hzs, e.symm⟩)

/-- TU rounding preserves the prescribed integral readings and cannot
increase the coordinate being minimized. Thus the real LP has the same
minimum and an integral optimizer. -/
theorem pair_minimum_real (hv : UnitSpace V) (hk : k ∈ S) (hx : ConePoint V x)
    (hp : ConePoint V v) (hi : v i = 0)
    (hs : ∀ s ∈ S, v s = x s + (if s = k then 1 else 0)) :
    ∃ w, ConePoint V w ∧ (∀ s ∈ S, w s = x s) ∧ w i ≤ 1 ∧
      ∀ y ∈ V, 0 ≤ y → (∀ s ∈ S, y s = (x s : ℝ)) → (w i : ℝ) ≤ y i := by
  obtain ⟨w, hw, he, hb, hm⟩ := pair_minimum hv hk hx hp hi hs
  refine ⟨w, hw, he, hb, fun y hy hn hys ↦ ?_⟩
  obtain ⟨z, hz, hr, hf⟩ := hv.round hy (-(LinearMap.proj i))
  have hc : ConePoint V z := ⟨hz, fun j ↦ (Int.floor_nonneg.mpr (hn j)).trans (hr j).1⟩
  have hs' (s : ι) (h : s ∈ S) : z s = x s :=
    le_antisymm (by simpa [hys s h] using (hr s).2) (by simpa [hys s h] using (hr s).1)
  exact (Int.cast_le.mpr (hm z hc hs')).trans (by simpa using hf)

end GroupOptimization.TrimodularIP.Neighbors

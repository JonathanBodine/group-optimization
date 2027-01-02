import TrimodularIP.Rounding.PairMinDual
import TrimodularIP.Rounding.FourMarks
import TrimodularIP.Sites.Shade

/-! # The minimum center reading for a prescribed pair of sites -/
set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Neighbors
open Circuits Sites Sites.Clique Finset Matrix
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)} {m : Fin 4 → ι}
  {a x v : ι → ℤ} {k : ι}

/-- At a minimum, a center reading of one would give a removable pair
with zero shade, preserving all prescribed site readings. -/
theorem zeroPair (hv : UnitSpace V) (he : Excludes V m) (hs : Shade V m 0 a)
    (hk : a k ≠ 0) (hx : ConePoint V x) (hp : ConePoint V v) (hi : v (m 0) = 0)
    (ha : a ⬝ᵥ x = 2) (hd : ∀ s, a s ≠ 0 → v s = x s + (if s = k then 1 else 0)) :
    ∃ w, ConePoint V w ∧ w (m 0) = 0 ∧ (∀ s, a s ≠ 0 → w s = x s) ∧ a ⬝ᵥ w = 2 := by
  let S := univ.filter fun s ↦ a s ≠ 0
  have hk' : k ∈ S := mem_filter.mpr ⟨mem_univ _,hk⟩
  obtain ⟨w,hw,hwx,hle,hmin⟩ := pair_minimum_dual hv hk' hx hp hi
    (fun s h ↦ hd s (mem_filter.mp h).2)
  have hfix (s) (h : a s ≠ 0) := hwx s (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hdot : a ⬝ᵥ w = 2 := by
    rw [← ha,dotProduct,dotProduct]
    refine sum_congr rfl fun s _ ↦ ?_
    by_cases h : a s = 0
    · rw [h,zero_mul,zero_mul]
    rw [hfix s h]
  refine ⟨w,hw,?_,hfix,hdot⟩
  by_contra hne
  have hn : 0 ≤ w (m 0) := hw.2 _
  have hc : w (m 0) = 1 := by omega
  have h4 : weight m w = 4 := by rw [hs.eval hw.1,hc] at hdot; omega
  obtain ⟨q,hq,hpos,hc',hr⟩ := hw.peel_at hv hne
  have hl := coord_le_weight m hpos 0
  obtain ⟨h1,hnot⟩ := he q hq hpos
  have hr0 := weight_nonneg m hr.2
  have hr1 := no_singleton hv he hr
  rw [weight_sub,h4] at hr0 hr1
  have h2 : weight m q = 2 * q (m 0) := by omega
  have hz := hs.vanish ⟨hq.elementary.mem,hpos⟩ h2
  have contra := hmin _ hr.1 (fun j ↦ by simpa using hr.2 j) (fun s h ↦ by
    rw [realVec_apply,Pi.sub_apply,hz s (mem_filter.mp h).2,sub_zero,hwx s h])
  rw [realVec_apply,Pi.sub_apply,hc'] at contra
  norm_num [hc] at contra

end GroupOptimization.TrimodularIP.Neighbors
